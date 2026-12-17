import PanZk.Zkvm.TransparentVmSpec
import Dsig.Spine.Sumcheck

/-! # The VM's sum-check combinators compute the pure verifier models

`Dsig.Spine.Sumcheck` holds the sum-check round verifiers of `dsig-field` as
pure functions over a commutative ring. This file proves that the
combinators of `TransparentVm` the child's verifiers are written with build
programs whose registers hold those functions' values on the transcript:
the messages are the field values at fixed offsets of the absorbed stream,
the challenges the field values at fixed offsets of the drawn stream.

* `verifyQuadRounds_spec`: `TransparentVm.verifyQuadRounds` checks nothing
  and returns registers holding the point and reduced claim of
  `Sumcheck.verifyQuad` (`quadRounds_model`).
* `eqEval_spec`: `TransparentVm.eqEval` holds `Sumcheck.eqEval`. -/

namespace PanZk.Zkvm.TransparentVmSumcheck

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec
open Dsig.BinField Dsig.Spine

set_option autoImplicit false

variable {S : Streams}

/-- Two lists of equal length related position by position. -/
inductive All₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All₂ R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → All₂ R as bs → All₂ R (a :: as) (b :: bs)

/-- Each register of `vs` holds the value at its position in `xs`. -/
abbrev HoldsL (S : Streams) (s : St) (vs : List V) (xs : List BinExt320) : Prop :=
  All₂ (Holds S s) vs xs

theorem HoldsL.mono {s s' : St} {c : Prop} {vs : List V} {xs : List BinExt320} (h : Ext S s s' c)
    (hv : HoldsL S s vs xs) : HoldsL S s' vs xs := by
  induction hv with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (h1.mono h) ih

theorem HoldsL.snoc {s : St} {vs : List V} {xs : List BinExt320} {v : V} {x : BinExt320}
    (hv : HoldsL S s vs xs) (h1 : Holds S s v x) : HoldsL S s (vs ++ [v]) (xs ++ [x]) := by
  induction hv with
  | nil => exact .cons h1 .nil
  | cons h2 _ ih => exact .cons h2 ih

/-- `lin c ts` holds `c + Σ κ_i x_i` when register `i` of `ts` holds `x_i`. -/
theorem lin_spec' {s : St} (h : Inv S s) (c : BinExt320) {ts : List (V × BinExt320)} {xs : List BinExt320}
    (hx : All₂ (fun t x => Holds S s t.1 x) ts xs) :
    Spec S s (TransparentVm.lin c ts) True
      (Val S s ((ts.zip xs).foldl (fun acc p => acc + p.1.2 * p.2) c)) := by
  refine value_spec h ?_
  show some (ts.foldl (fun acc t => acc + t.2 * (den S s).x t.1) c) = some _
  congr 1
  induction hx generalizing c with
  | nil => rfl
  | cons h1 _ ih => simp only [List.foldl_cons, List.zip_cons_cons]; rw [h1.2]; exact ih _

/-- `recv1` in terms of the position's absorbed count and drawn-from calls. -/
theorem recv1_at {s : St} (h : Inv S s) :
    Spec S s recv1 True (fun a s' => Holds S s' a (extAt S 0 s.cur.apos) ∧ s'.cur.apos = s.cur.apos + 5 ∧
      s'.cur.sblocks = s.cur.sblocks ∧ s'.cur.squeezing = false ∧ s'.epos = s.epos) :=
  (recv1_spec h).conseq Iff.rfl fun _ _ _ hq =>
    ⟨hq.1, by rw [hq.2.1, absorbN_apos], by rw [hq.2.1, absorbN_sblocks], by rw [hq.2.1]; exact absorbN_squeezing 4 _,
      hq.2.2⟩

/-- `challenge` after an absorb: the field value at word `17 b` of the drawn
stream, `b` the drawn-from calls so far. -/
theorem challenge_at {s : St} (h : Inv S s) (hsq : s.cur.squeezing = false) :
    Spec S s challenge True (fun a s' => Holds S s' a (extAt S 1 (17 * s.cur.sblocks)) ∧
      s'.cur.apos = s.cur.apos ∧ s'.cur.sblocks = s.cur.sblocks + 1 ∧ s'.cur.squeezing = true ∧
      s'.epos = s.epos) := by
  obtain ⟨d1, d2, d3, d4⟩ := draw_five s.cur hsq
  exact (challenge_spec h).conseq Iff.rfl fun _ _ _ hq =>
    ⟨d1 ▸ hq.1, by rw [hq.2.1, d2], by rw [hq.2.1, d3], by rw [hq.2.1, d4], hq.2.2⟩

/-! ## Degree-two rounds -/

/-- The claim after `i` degree-two rounds whose messages `(c0, c2)` are the
field values at absorbed words `a + 10 j` and `a + 10 j + 5` and whose
challenges are the field values at drawn words `17 (b + j)`. -/
def quadClaim (S : Streams) (a b : Nat) (x : BinExt320) : Nat → BinExt320
  | 0 => x
  | i + 1 => Dsig.Crypto.HiddenAlgebra.quadNext (quadClaim S a b x i) (extAt S 0 (a + 10 * i))
      (extAt S 0 (a + 10 * i + 5)) (extAt S 1 (17 * (b + i)))

/-- The challenge of round `i`. -/
def roundCh (S : Streams) (b i : Nat) : BinExt320 := extAt S 1 (17 * (b + i))

/-- **`verifyQuadRounds`.** From a position with `a` absorbed words and `b`
drawn-from calls, `vars` degree-two rounds on a claim register holding `x`
check nothing and return the challenges and the reduced claim. -/
theorem verifyQuadRounds_spec {s : St} (h : Inv S s) {claim : V} {x : BinExt320} (hc : Holds S s claim x)
    (vars : Nat) :
    Spec S s (verifyQuadRounds claim vars) True (fun r s' =>
      HoldsL S s' r.1 ((List.range vars).map (roundCh S s.cur.sblocks)) ∧
      Holds S s' r.2 (quadClaim S s.cur.apos s.cur.sblocks x vars) ∧
      s'.cur.apos = s.cur.apos + 10 * vars ∧ s'.cur.sblocks = s.cur.sblocks + vars ∧
      (0 < vars → s'.cur.squeezing = true) ∧ (vars = 0 → s'.cur = s.cur) ∧ s'.epos = s.epos) := by
  unfold verifyQuadRounds
  refine Spec.bindT ((Spec.forIn _ (List.range vars) (fun i g s' =>
      Holds S s' g.1 (quadClaim S s.cur.apos s.cur.sblocks x i) ∧
      HoldsL S s' g.2 ((List.range i).map (roundCh S s.cur.sblocks)) ∧
      s'.cur.apos = s.cur.apos + 10 * i ∧ s'.cur.sblocks = s.cur.sblocks + i ∧
      (0 < i → s'.cur.squeezing = true) ∧ (i = 0 → s'.cur = s.cur) ∧ s'.epos = s.epos)
    (fun _ => True) ?step (claim, []) s h ⟨hc, All₂.nil, rfl, rfl, fun h0 => absurd h0 (Nat.lt_irrefl 0), fun _ => rfl, rfl⟩).conseq
    (by simp) fun _ _ _ hq => hq) ?fin
  case fin =>
    rintro ⟨cl, pt⟩ s1 hE hI
    rw [List.length_range] at hI
    exact Spec.pure hE.inv _ ⟨hI.2.1, hI.1, hI.2.2⟩
  case step =>
    rintro i hi ⟨cl, pt⟩ s1 h1 ⟨hcl, hpt, ha, hb, -, -, he⟩
    refine Spec.bindT (recv1_at h1) ?_
    rintro c0 s2 hE2 ⟨hc0, ha2, hb2, hq2, he2⟩
    refine Spec.bindT (recv1_at hE2.inv) ?_
    rintro c2 s3 hE3 ⟨hc2, ha3, hb3, hq3, he3⟩
    refine Spec.bindT (challenge_at hE3.inv hq3) ?_
    rintro r s4 hE4 ⟨hr, ha4, hb4, hq4, he4⟩
    refine Spec.bindT (mul_spec hE4.inv (hc2.mono hE4) hr) ?_
    rintro m s5 hE5 ⟨hm, hcur5, he5⟩
    have hcl5 := (((hcl.mono hE2).mono hE3).mono hE4).mono hE5
    refine Spec.bindT (lin_spec' hE5.inv 0
      (.cons hcl5 (.cons ((hc2.mono hE4).mono hE5) (.cons hm .nil)))) ?_
    rintro inner s6 hE6 ⟨hin, hcur6, he6⟩
    refine Spec.bindT (mul_spec hE6.inv hin ((hr.mono hE5).mono hE6)) ?_
    rintro m2 s7 hE7 ⟨hm2, hcur7, he7⟩
    refine Spec.bindT (add_spec hE7.inv (((((hc0.mono hE3).mono hE4).mono hE5).mono hE6).mono hE7) hm2) ?_
    rintro cl' s8 hE8 ⟨hcl', hcur8, he8⟩
    have hcur : s8.cur = s4.cur := by rw [hcur8, hcur7, hcur6, hcur5]
    refine Spec.pure hE8.inv _ ⟨(cl', pt ++ [r]), rfl, ?_, ?_, ?_, ?_, fun _ => by rw [hcur, hq4],
      fun h0 => absurd h0 (Nat.succ_ne_zero i), by rw [he8, he7, he6, he5, he4, he3, he2, he]⟩
    · have e : quadClaim S s.cur.apos s.cur.sblocks x (i + 1) =
          extAt S 0 s1.cur.apos + (0 + (1 : BinExt320) * quadClaim S s.cur.apos s.cur.sblocks x i +
            1 * extAt S 0 s2.cur.apos + 1 * (extAt S 0 s2.cur.apos * extAt S 1 (17 * s3.cur.sblocks))) *
            extAt S 1 (17 * s3.cur.sblocks) := by
        rw [quadClaim, Dsig.Crypto.HiddenAlgebra.quadNext, ha2, hb3, hb2, ha, hb]
        grind
      rw [e]; exact hcl'
    · have hpt8 := ((((hpt.mono hE2).mono hE3).mono hE4).mono hE5 |>.mono hE6 |>.mono hE7 |>.mono hE8)
      have hr8 := ((((hr.mono hE5).mono hE6).mono hE7).mono hE8)
      rw [List.range_succ, List.map_append]
      refine hpt8.snoc ?_
      show Holds S s8 r (extAt S 1 (17 * (s.cur.sblocks + i)))
      rw [← hb, ← hb2, ← hb3]; exact hr8
    · rw [hcur, ha4, ha3, ha2, ha]; omega
    · rw [hcur, hb4, hb3, hb2, hb]; omega

/-- The messages of `n` degree-two rounds from absorbed word `a`. -/
def quadMsgs (S : Streams) (a n : Nat) : List (BinExt320 × BinExt320) :=
  (List.range n).map fun i => (extAt S 0 (a + 10 * i), extAt S 0 (a + 10 * i + 5))

theorem quadRounds_snoc (ch : Nat → BinExt320) :
    ∀ (l : List (BinExt320 × BinExt320)) (pos : Nat) (claim c0 c2 : BinExt320),
      Sumcheck.quadRounds ch pos claim (l ++ [(c0, c2)]) =
        Dsig.Crypto.HiddenAlgebra.quadNext (Sumcheck.quadRounds ch pos claim l) c0 c2 (ch (pos + l.length))
  | [], _, _, _, _ => rfl
  | (d0, d2) :: l, pos, claim, c0, c2 => by
    show Sumcheck.quadRounds ch (pos + 1) _ (l ++ [(c0, c2)]) = _
    rw [quadRounds_snoc ch l]
    show _ = Dsig.Crypto.HiddenAlgebra.quadNext (Sumcheck.quadRounds ch (pos + 1) _ l) c0 c2 _
    rw [List.length_cons, show pos + 1 + l.length = pos + (l.length + 1) by omega]

/-- **The registers of `verifyQuadRounds` hold `Sumcheck.verifyQuad`**: on the
messages `quadMsgs S a vars` and the challenges `roundCh S b`, the pure
verifier returns the point and the claim of `verifyQuadRounds_spec`. -/
theorem quadRounds_model (a b : Nat) (x : BinExt320) (vars : Nat) :
    Sumcheck.verifyQuad x (quadMsgs S a vars) vars (roundCh S b) 0 =
      some ((List.range vars).map (roundCh S b), quadClaim S a b x vars) := by
  have hq : ∀ n, Sumcheck.quadRounds (roundCh S b) 0 x (quadMsgs S a n) = quadClaim S a b x n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [quadMsgs, List.range_succ, List.map_append, List.map_singleton, quadRounds_snoc]
      rw [show (List.range n).map (fun i => (extAt S 0 (a + 10 * i), extAt S 0 (a + 10 * i + 5))) = quadMsgs S a n
        from rfl, ih, show (quadMsgs S a n).length = n by simp [quadMsgs], Nat.zero_add]
      rfl
  have hl : (quadMsgs S a vars).length = vars := by simp [quadMsgs]
  simp [Sumcheck.verifyQuad, hl, hq]

/-! ## `eq` -/

theorem eqEval_loop (body : V × V → V → VM (ForInStep V))
    (hbody : ∀ (x y : V) (xv yv : BinExt320) (acc : V) (a : BinExt320) (s : St), TransparentVmSpec.Inv S s →
      Holds S s x xv → Holds S s y yv → Holds S s acc a →
      Spec S s (body (x, y) acc) True
        (fun r s' => ∃ acc', r = ForInStep.yield acc' ∧ Val S s (a * (1 + xv + yv)) acc' s')) :
    ∀ (xs ys : List V) (xv yv : List BinExt320) (s : St) (acc : V) (a : BinExt320), TransparentVmSpec.Inv S s →
      HoldsL S s xs xv → HoldsL S s ys yv → Holds S s acc a →
      Spec S s (forIn (xs.zip ys) acc body) True (Val S s (a * Sumcheck.eqEval xv yv))
  | [], ys, xv, yv, s, acc, a, hs, hx, _, ha => by
    cases hx
    rw [List.zip_nil_left, List.forIn_nil]
    exact Spec.pure hs acc ⟨by rw [show Sumcheck.eqEval ([] : List BinExt320) yv = 1 from rfl,
      Lean.Grind.Semiring.mul_one]; exact ha, rfl, rfl⟩
  | x :: xs, [], xv, yv, s, acc, a, hs, hx, hy, ha => by
    cases hy; cases hx
    rw [List.zip_nil_right, List.forIn_nil]
    exact Spec.pure hs acc ⟨by rw [show Sumcheck.eqEval (_ :: _ : List BinExt320) [] = 1 from rfl,
      Lean.Grind.Semiring.mul_one]; exact ha, rfl, rfl⟩
  | x :: xs, y :: ys, xv, yv, s, acc, a, hs, hx, hy, ha => by
    cases hx with
    | cons hx1 hxs =>
    cases hy with
    | cons hy1 hys =>
    rename_i xb xbs yb ybs
    rw [List.zip_cons_cons, List.forIn_cons]
    refine Spec.bindT (hbody x y xb yb acc a s hs hx1 hy1 ha) ?_
    rintro r s1 hE ⟨acc', rfl, hacc, hcur, hep⟩
    refine (eqEval_loop body hbody xs ys xbs ybs s1 acc' _ hE.inv (HoldsL.mono hE hxs) (HoldsL.mono hE hys) hacc).conseq
      Iff.rfl ?_
    intro r' s2 _ ⟨hv, hc2, he2⟩
    refine ⟨?_, hc2.trans hcur, he2.trans hep⟩
    have e : a * Sumcheck.eqEval (xb :: xbs) (yb :: ybs) = a * (1 + xb + yb) * Sumcheck.eqEval xbs ybs := by
      show a * ((1 - xb - yb + xb * yb + xb * yb) * Sumcheck.eqEval xbs ybs) = _
      grind
    rw [e]; exact hv

/-- **`eqEval`** holds `Sumcheck.eqEval` of the two points' values and checks nothing. -/
theorem eqEval_spec {s : St} (h : TransparentVmSpec.Inv S s) {xs ys : List V} {xv yv : List BinExt320}
    (hx : HoldsL S s xs xv) (hy : HoldsL S s ys yv) :
    Spec S s (TransparentVm.eqEval xs ys) True (Val S s (Sumcheck.eqEval xv yv)) := by
  unfold TransparentVm.eqEval
  refine Spec.bindT (const_spec h 1) ?_
  rintro acc s1 hE ⟨hacc, hcur, hep⟩
  refine Spec.bindT (eqEval_loop _ ?_ xs ys xv yv s1 acc 1 hE.inv (hx.mono hE) (hy.mono hE) hacc) ?_
  · intro x y xb yb acc a s2 h2 hx1 hy1 ha
    refine Spec.bindT (lin_spec' h2 1 (.cons hx1 (.cons hy1 .nil))) ?_
    rintro l s3 hE3 ⟨hl, hc3, he3⟩
    refine Spec.bindT (mul_spec hE3.inv (ha.mono hE3) hl) ?_
    rintro m s4 hE4 ⟨hm, hc4, he4⟩
    refine Spec.pure hE4.inv _ ⟨m, rfl, ?_, hc4.trans hc3, he4.trans he3⟩
    have e : a * (1 + xb + yb) = a * (1 + (1 : BinExt320) * xb + 1 * yb) := by grind
    rw [e]; exact hm
  · rintro r s2 hE2 ⟨hv, hc2, he2⟩
    refine Spec.pure hE2.inv _ ⟨?_, hc2.trans hcur, he2.trans hep⟩
    have e : Sumcheck.eqEval xv yv = 1 * Sumcheck.eqEval xv yv := by grind
    rw [e]; exact hv

#assert_std_axioms verifyQuadRounds_spec quadRounds_model eqEval_spec

end PanZk.Zkvm.TransparentVmSumcheck
