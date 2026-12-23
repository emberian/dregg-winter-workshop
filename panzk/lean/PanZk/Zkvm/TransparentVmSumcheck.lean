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

variable {F : ChallengeField}

variable {S : Streams}

/-- Two lists of equal length related position by position. -/
inductive All₂ {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : All₂ R [] []
  | cons {a : α} {b : β} {as : List α} {bs : List β} : R a b → All₂ R as bs → All₂ R (a :: as) (b :: bs)

/-- Each register of `vs` holds the value at its position in `xs`. -/
abbrev HoldsL (S : Streams) (s : St F) (vs : List V) (xs : List F.E) : Prop :=
  All₂ (Holds S s) vs xs

theorem HoldsL.mono {s s' : St F} {c : Prop} {vs : List V} {xs : List F.E} (h : Ext S s s' c)
    (hv : HoldsL S s vs xs) : HoldsL S s' vs xs := by
  induction hv with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (h1.mono h) ih

theorem HoldsL.snoc {s : St F} {vs : List V} {xs : List F.E} {v : V} {x : F.E}
    (hv : HoldsL S s vs xs) (h1 : Holds S s v x) : HoldsL S s (vs ++ [v]) (xs ++ [x]) := by
  induction hv with
  | nil => exact .cons h1 .nil
  | cons h2 _ ih => exact .cons h2 ih

/-- `lin c ts` holds `c + Σ κ_i x_i` when register `i` of `ts` holds `x_i`. -/
theorem lin_spec' {s : St F} (h : Inv S s) (c : F.E) {ts : List (V × F.E)} {xs : List F.E}
    (hx : All₂ (fun t x => Holds S s t.1 x) ts xs) :
    Spec S s (TransparentVm.lin c ts) True
      (Val S s ((ts.zip xs).foldl (fun acc p => acc + p.1.2 * p.2) c)) := by
  refine value_spec h ?_
  show some (ts.foldl (fun acc t => acc + t.2 * (den S s).x t.1) c) = some _
  congr 1
  induction hx generalizing c with
  | nil => rfl
  | cons h1 _ ih => simp only [List.foldl_cons, List.zip_cons_cons]; rw [h1.2]; exact ih _

/-- A value of the field has a word. -/
theorem words_pos (F : ChallengeField) : 0 < F.words := F.m.pos

/-- `recv1` in terms of the position's absorbed count and drawn-from calls. -/
theorem recv1_at {s : St F} (h : Inv S s) :
    Spec S s recv1 True (fun a s' => Holds S s' a (extAt S 0 s.cur.apos) ∧ s'.cur.apos = s.cur.apos + F.words ∧
      s'.cur.sblocks = s.cur.sblocks ∧ s'.cur.squeezing = false ∧ s'.epos = s.epos) :=
  (recv1_spec h).conseq Iff.rfl fun _ _ _ hq =>
    ⟨hq.1, by rw [hq.2.1, absorbN_apos], by rw [hq.2.1, absorbN_sblocks],
      by rw [hq.2.1, ← Nat.succ_pred_eq_of_pos (words_pos F)]; exact absorbN_squeezing _ _, hq.2.2⟩

/-- `challenge` after an absorb: the field value at word `17 b` of the drawn
stream, `b` the drawn-from calls so far. Its words are of one block (`OneBlock`). -/
theorem challenge_at [OneBlock F] {s : St F} (h : Inv S s) (hsq : s.cur.squeezing = false) :
    Spec S s challenge True (fun a s' => Holds S s' a (extAt S 1 (17 * s.cur.sblocks)) ∧
      s'.cur.apos = s.cur.apos ∧ s'.cur.sblocks = s.cur.sblocks + 1 ∧ s'.cur.squeezing = true ∧
      s'.epos = s.epos) := by
  obtain ⟨d1, d2, d3, d4⟩ := draw_words s.cur hsq F.words OneBlock.words_le
  exact (challenge_spec h).conseq Iff.rfl fun _ _ _ hq =>
    ⟨d1 ▸ hq.1, by rw [hq.2.1, d2], by rw [hq.2.1, d3], by rw [hq.2.1, d4], hq.2.2⟩

/-! ## Degree-two rounds -/

/-- The claim after `i` degree-two rounds whose messages `(c0, c2)` are the
field values at absorbed words `a + 2 w j` and `a + 2 w j + w`, `w = F.words`, and whose
challenges are the field values at drawn words `17 (b + j)`. -/
def quadClaim (S : Streams) (a b : Nat) (x : F.E) : Nat → F.E
  | 0 => x
  | i + 1 => Dsig.Crypto.HiddenAlgebra.quadNext (quadClaim S a b x i) (extAt S 0 (a + 2 * F.words * i))
      (extAt S 0 (a + 2 * F.words * i + F.words)) (extAt S 1 (17 * (b + i)))

/-- The challenge of round `i`. -/
def roundCh (S : Streams) (b i : Nat) : F.E := extAt S 1 (17 * (b + i))

/-- **`verifyQuadRounds`.** From a position with `a` absorbed words and `b`
drawn-from calls, `vars` degree-two rounds on a claim register holding `x`
check nothing and return the challenges and the reduced claim. -/
theorem quadRoundsSteps_spec [OneBlock F] {s : St F} (h : Inv S s) {claim : V} {x : F.E} (hc : Holds S s claim x)
    (vars : Nat) :
    Spec S s (quadRoundsSteps claim vars) True (fun r s' =>
      HoldsL S s' r.1 ((List.range vars).map (roundCh S s.cur.sblocks)) ∧
      Holds S s' r.2 (quadClaim S s.cur.apos s.cur.sblocks x vars) ∧
      s'.cur.apos = s.cur.apos + 2 * F.words * vars ∧ s'.cur.sblocks = s.cur.sblocks + vars ∧
      (0 < vars → s'.cur.squeezing = true) ∧ (vars = 0 → s'.cur = s.cur) ∧ s'.epos = s.epos) := by
  unfold quadRoundsSteps
  refine Spec.bindT ((Spec.forIn _ (List.range vars) (fun i g s' =>
      Holds S s' g.1 (quadClaim S s.cur.apos s.cur.sblocks x i) ∧
      HoldsL S s' g.2 ((List.range i).map (roundCh S s.cur.sblocks)) ∧
      s'.cur.apos = s.cur.apos + 2 * F.words * i ∧ s'.cur.sblocks = s.cur.sblocks + i ∧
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
          extAt S 0 s1.cur.apos + (0 + (1 : F.E) * quadClaim S s.cur.apos s.cur.sblocks x i +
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
    · rw [hcur, ha4, ha3, ha2, ha, Nat.mul_succ]; omega
    · rw [hcur, hb4, hb3, hb2, hb]; omega

theorem verifyQuadRounds_spec [OneBlock F] {s : St F} (h : Inv S s) {claim : V} {x : F.E} (hc : Holds S s claim x)
    (vars : Nat) :
    Spec S s (verifyQuadRounds claim vars) True (fun r s' =>
      HoldsL S s' r.1 ((List.range vars).map (roundCh S s.cur.sblocks)) ∧
      Holds S s' r.2 (quadClaim S s.cur.apos s.cur.sblocks x vars) ∧
      s'.cur.apos = s.cur.apos + 2 * F.words * vars ∧ s'.cur.sblocks = s.cur.sblocks + vars ∧
      (0 < vars → s'.cur.squeezing = true) ∧ (vars = 0 → s'.cur = s.cur) ∧ s'.epos = s.epos) :=
  marked_spec _ _ _ _ (quadRoundsSteps_spec (h) hc vars) fun _ _ _ h => h

/-- The messages of `n` degree-two rounds from absorbed word `a`. -/
def quadMsgs (S : Streams) (a n : Nat) : List (F.E × F.E) :=
  (List.range n).map fun i => (extAt S 0 (a + 2 * F.words * i), extAt S 0 (a + 2 * F.words * i + F.words))

theorem quadRounds_snoc (ch : Nat → F.E) :
    ∀ (l : List (F.E × F.E)) (pos : Nat) (claim c0 c2 : F.E),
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
theorem quadRounds_model (a b : Nat) (x : F.E) (vars : Nat) :
    Sumcheck.verifyQuad x (quadMsgs S a vars) vars (roundCh S b) 0 =
      some ((List.range vars).map (roundCh S b), quadClaim S a b x vars) := by
  have hq : ∀ n, Sumcheck.quadRounds (roundCh S b) 0 x (quadMsgs S a n) = quadClaim S a b x n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [quadMsgs, List.range_succ, List.map_append, List.map_singleton, quadRounds_snoc]
      rw [show (List.range n).map (fun i => ((extAt S 0 (a + 2 * F.words * i) : F.E),
          (extAt S 0 (a + 2 * F.words * i + F.words) : F.E))) = quadMsgs S a n
        from rfl, ih, show (quadMsgs (F := F) S a n).length = n by simp [quadMsgs], Nat.zero_add]
      rfl
  have hl : (quadMsgs (F := F) S a vars).length = vars := by simp [quadMsgs]
  simp [Sumcheck.verifyQuad, hl, hq]

/-! ## `eq` -/

theorem eqEval_loop (body : V × V → V → VM F (ForInStep V))
    (hbody : ∀ (x y : V) (xv yv : F.E) (acc : V) (a : F.E) (s : St F), TransparentVmSpec.Inv S s →
      Holds S s x xv → Holds S s y yv → Holds S s acc a →
      Spec S s (body (x, y) acc) True
        (fun r s' => ∃ acc', r = ForInStep.yield acc' ∧ Val S s (a * (1 + xv + yv)) acc' s')) :
    ∀ (xs ys : List V) (xv yv : List F.E) (s : St F) (acc : V) (a : F.E), TransparentVmSpec.Inv S s →
      HoldsL S s xs xv → HoldsL S s ys yv → Holds S s acc a →
      Spec S s (forIn (xs.zip ys) acc body) True (Val S s (a * Sumcheck.eqEval xv yv))
  | [], ys, xv, yv, s, acc, a, hs, hx, _, ha => by
    cases hx
    rw [List.zip_nil_left, List.forIn_nil]
    exact Spec.pure hs acc ⟨by rw [show Sumcheck.eqEval ([] : List F.E) yv = 1 from rfl,
      Lean.Grind.Semiring.mul_one]; exact ha, rfl, rfl⟩
  | x :: xs, [], xv, yv, s, acc, a, hs, hx, hy, ha => by
    cases hy; cases hx
    rw [List.zip_nil_right, List.forIn_nil]
    exact Spec.pure hs acc ⟨by rw [show Sumcheck.eqEval (_ :: _ : List F.E) [] = 1 from rfl,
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
theorem eqEval_spec {s : St F} (h : TransparentVmSpec.Inv S s) {xs ys : List V} {xv yv : List F.E}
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
    have e : a * (1 + xb + yb) = a * (1 + (1 : F.E) * xb + 1 * yb) := by grind
    rw [e]; exact hm
  · rintro r s2 hE2 ⟨hv, hc2, he2⟩
    refine Spec.pure hE2.inv _ ⟨?_, hc2.trans hcur, he2.trans hep⟩
    have e : Sumcheck.eqEval xv yv = 1 * Sumcheck.eqEval xv yv := by grind
    rw [e]; exact hv

/-! ## A round of any degree

`TransparentVm.reduceRound` evaluates the round polynomial by Lagrange
interpolation with one weight per node, `1 / Π_{j ≠ i} (node i + node j)`;
`Sumcheck.interpolateAt` (Rust `poly::interpolate_at`) inverts the product of
all denominators once. `reduceRound_model` proves the two agree: the nodes
`0 .. d` are distinct elements, so no denominator is zero. -/

/-- The first word of the base field's element `n`. -/
theorem node_head (n : Nat) : (node (F := F) n).1.headD (GF2_64.ofNat 0) = GF2_64.ofNat n := by
  obtain ⟨k, hk⟩ : ∃ k, F.words = k + 1 := ⟨F.words - 1, (Nat.succ_pred_eq_of_pos (words_pos F)).symm⟩
  show ((List.range F.words).map fun l =>
    GF2_64.ofNat (((List.range F.words).map fun j => if j = 0 then n else 0).getD l 0)).headD _ = _
  rw [hk, List.range_succ_eq_map]
  simp

theorem node_inj {i j : Nat} (hi : i < 2 ^ 64) (hj : j < 2 ^ 64) (h : node (F := F) i = node j) : i = j := by
  have h1 := congrArg (fun x : F.E => (x.1.headD (GF2_64.ofNat 0)).val) h
  simp only [node_head] at h1
  simp [GF2_64.ofNat] at h1
  omega

theorem mul_ne_zero' {a b : F.E} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  intro h
  have h1 : a * a⁻¹ = 1 := Lean.Grind.Field.mul_inv_cancel ha
  apply hb
  have : b = a⁻¹ * (a * b) := by grind
  rw [this, h]; grind

theorem foldl_mul_start (f : Nat → F.E) :
    ∀ (L : List Nat) (y : F.E), L.foldl (fun a j => a * f j) y = y * L.foldl (fun a j => a * f j) 1
  | [], y => by simp only [List.foldl_nil]; grind
  | x :: L, y => by
    simp only [List.foldl_cons]
    rw [foldl_mul_start f L (y * f x), foldl_mul_start f L (1 * f x)]; grind

theorem foldl_mul_ne_zero (f : Nat → F.E) :
    ∀ (L : List Nat), (∀ j ∈ L, f j ≠ 0) → L.foldl (fun a j => a * f j) 1 ≠ 0
  | [], _ => by simp only [List.foldl_nil]; exact fun h => Lean.Grind.Field.zero_ne_one h.symm
  | x :: L, h => by
    simp only [List.foldl_cons]
    rw [foldl_mul_start f L (1 * f x)]
    refine mul_ne_zero' ?_ (foldl_mul_ne_zero f L fun j hj => h j (List.mem_cons_of_mem _ hj))
    rw [Lean.Grind.Semiring.one_mul]; exact h x (List.mem_cons_self ..)

/-- A product over a list without repetition splits off the factor of any member. -/
theorem prod_split (g : Nat → F.E) (i : Nat) :
    ∀ (L : List Nat), L.Nodup → i ∈ L →
      L.foldl (fun a k => a * g k) 1 = g i * (L.filter fun k => decide (k ≠ i)).foldl (fun a k => a * g k) 1
  | [], _, hm => nomatch hm
  | x :: L, hn, hm => by
    have hn' := List.nodup_cons.mp hn
    simp only [List.foldl_cons]
    rw [foldl_mul_start g L (1 * g x)]
    by_cases hx : x = i
    · subst hx
      have hf : (x :: L).filter (fun k => decide (k ≠ x)) = L := by
        rw [List.filter_cons_of_neg (by simp)]
        exact List.filter_eq_self.mpr fun k hk => by
          simp only [decide_eq_true_eq]; exact fun e => hn'.1 (e ▸ hk)
      rw [hf]; grind
    · have hi : i ∈ L := by
        rcases List.mem_cons.mp hm with e | e
        · exact absurd e.symm hx
        · exact e
      rw [List.filter_cons_of_pos (by simpa using hx), List.foldl_cons,
        foldl_mul_start g _ (1 * g x), prod_split g i L hn'.2 hi]
      grind

/-- The VM's product over `j ≠ i` (filter by `!=`, any start) is `Sumcheck.prodExcept`. -/
theorem prodExcept_eq (n i : Nat) (f g : Nat → F.E) (h : ∀ j, f j = g j) (y : F.E) :
    ((List.range n).filter (· != i)).foldl (fun acc j => acc * f j) y = y * Sumcheck.prodExcept n i g := by
  rw [foldl_mul_start f _ y, show f = g from funext h]
  unfold Sumcheck.prodExcept
  congr 2

/-- No interpolation denominator is zero: the nodes below `2 ^ 64` are distinct. -/
theorem den_ne_zero (n : Nat) (hn : n ≤ 2 ^ 64) (k : Nat) (hk : k < n) :
    Sumcheck.prodExcept n k (fun j => node (F := F) k - node j) ≠ 0 := by
  unfold Sumcheck.prodExcept
  refine foldl_mul_ne_zero _ _ fun j hj => ?_
  obtain ⟨hj1, hj2⟩ := List.mem_filter.mp hj
  have hjn : j < n := List.mem_range.mp hj1
  intro h0
  have : node (F := F) k = node j := by grind
  exact (of_decide_eq_true hj2) (node_inj (by omega) (by omega) this).symm

/-- The values the round polynomial takes at the nodes `0 .. d`: `p(0)` sent,
`p(1) = claim + p(0)`, then the rest of the message. -/
def rrYs (c : F.E) (ms : List F.E) : List F.E := [ms.getD 0 0, c + ms.getD 0 0] ++ ms.drop 1

/-- `y_i · Π_{j ≠ i} (node j + r)`, as the VM multiplies it. -/
def rrNum (d : Nat) (ys : List F.E) (r : F.E) (i : Nat) : F.E :=
  ((List.range (d + 1)).filter (· != i)).foldl (fun acc j => acc * (node j + 1 * r)) (ys.getD i 0)

/-- The value `TransparentVm.reduceRound` computes: `Σ_i w_i · y_i · Π_{j ≠ i} (node j + r)`. -/
def rrVal (d : Nat) (c : F.E) (ms : List F.E) (r : F.E) : F.E :=
  ((List.range (d + 1)).map fun i => ((cachedWeights F d).getD i 0, rrNum d (rrYs c ms) r i)).foldl
    (fun acc p => acc + p.1 * p.2) 0

theorem foldl_congr_mem {α : Type} (f g : F.E → α → F.E) :
    ∀ (L : List α) (a : F.E), (∀ acc, ∀ i ∈ L, f acc i = g acc i) → L.foldl f a = L.foldl g a
  | [], _, _ => rfl
  | x :: L, a, h => by
    simp only [List.foldl_cons]
    rw [h a x (List.mem_cons_self ..)]
    exact foldl_congr_mem f g L _ fun acc i hi => h acc i (List.mem_cons_of_mem _ hi)

/-- **`rrVal` is `Sumcheck.reduceRound`** (Rust `sumcheck::reduce_round`) for a
message of `d ≥ 1` values. -/
theorem reduceRound_model (d : Nat) (hd : 0 < d) (hd64 : d < 2 ^ 64) (c : F.E) (ms : List F.E)
    (hm : ms.length = d) (r : F.E) :
    Sumcheck.reduceRound node F.inv c ms d r = some (rrVal d c ms r) := by
  have hys : rrYs c ms = ms.headD 0 :: (c - ms.headD 0) :: ms.tail := by
    unfold rrYs; cases ms <;> simp <;> grind
  have hlen : (ms.headD 0 :: (c - ms.headD 0) :: ms.tail).length = d + 1 := by
    simp only [List.length_cons, List.length_tail, hm]; omega
  unfold Sumcheck.reduceRound Sumcheck.decodeRoundEvals
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by rw [hm]; omega))]
  simp only [Option.map_some]
  congr 1
  unfold Sumcheck.interpolateAt
  dsimp only
  rw [hlen, ← hys]
  unfold rrVal
  rw [List.foldl_map]
  refine foldl_congr_mem _ _ _ _ fun acc i hi => ?_
  have hi' : i < d + 1 := List.mem_range.mp hi
  -- the weight, the numerator, and the denominators' product
  have hW : (cachedWeights F d).getD i 0 = (Sumcheck.prodExcept (d + 1) i fun j => node (F := F) i - node j)⁻¹ := by
    rw [cachedWeights_eq, lagrangeWeights, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi']
    simp only [Option.map_some, Option.getD_some]
    rw [prodExcept_eq (d + 1) i _ (fun j => node (F := F) i - node j) (fun j => by grind) 1, Lean.Grind.Semiring.one_mul]
    rfl
  have hN : rrNum d (rrYs c ms) r i =
      (rrYs c ms).getD i 0 * Sumcheck.prodExcept (d + 1) i fun j => r - node j :=
    prodExcept_eq (d + 1) i _ _ (fun j => by grind) _
  have hsplit := prod_split (fun k => Sumcheck.prodExcept (d + 1) k fun j => node (F := F) k - node j) i
    (List.range (d + 1)) List.nodup_range hi
  have hden := den_ne_zero (F := F) (d + 1) (by omega) i hi'
  have hE : Sumcheck.prodExcept (d + 1) i (fun k => Sumcheck.prodExcept (d + 1) k fun j => node (F := F) k - node j) ≠ 0 := by
    unfold Sumcheck.prodExcept
    refine foldl_mul_ne_zero _ _ fun k hk => ?_
    exact den_ne_zero (d + 1) (by omega) k (List.mem_range.mp (List.mem_filter.mp hk).1)
  have h1 := Lean.Grind.Field.mul_inv_cancel (mul_ne_zero' hden hE)
  have h2 := Lean.Grind.Field.mul_inv_cancel hden
  show acc + (rrYs c ms).getD i 0 * (((List.range (d + 1)).foldl (fun a k =>
      a * Sumcheck.prodExcept (d + 1) k fun j => node (F := F) k - node j) 1)⁻¹ *
      Sumcheck.prodExcept (d + 1) i fun k => Sumcheck.prodExcept (d + 1) k fun j => node (F := F) k - node j) *
      Sumcheck.prodExcept (d + 1) i (fun j => r - node j) = _
  rw [hW, hN, hsplit, show Sumcheck.prodExcept (d + 1) i (fun k => Sumcheck.prodExcept (d + 1) k fun j => node (F := F) k - node j) =
    ((List.range (d + 1)).filter fun k => decide (k ≠ i)).foldl (fun a k =>
      a * Sumcheck.prodExcept (d + 1) k fun j => node (F := F) k - node j) 1 from rfl] at *
  grind

theorem All₂.imp {α β : Type} {R R' : α → β → Prop} (h : ∀ a b, R a b → R' a b) {as : List α} {bs : List β}
    (hr : All₂ R as bs) : All₂ R' as bs := by
  induction hr with
  | nil => exact .nil
  | cons h1 _ ih => exact .cons (h _ _ h1) ih

theorem All₂.snoc {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} {a : α} {b : β}
    (hr : All₂ R as bs) (h1 : R a b) : All₂ R (as ++ [a]) (bs ++ [b]) := by
  induction hr with
  | nil => exact .cons h1 .nil
  | cons h2 _ ih => exact .cons h2 ih

theorem All₂.drop1 {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (hr : All₂ R as bs) :
    All₂ R (as.drop 1) (bs.drop 1) := by
  cases hr with
  | nil => exact .nil
  | cons _ h => exact h

theorem All₂.getD {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (hr : All₂ R as bs) (a0 : α)
    (b0 : β) : ∀ i, i < as.length → R (as.getD i a0) (bs.getD i b0) := by
  induction hr with
  | nil => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | cons h1 _ ih =>
    intro i hi
    cases i with
    | zero => exact h1
    | succ i => exact ih i (Nat.lt_of_succ_lt_succ hi)

/-- A term of a `lin`: its coefficient and the value its register holds. -/
def TermRel (S : Streams) (s : St F) (t : V × F.E) (p : F.E × F.E) : Prop :=
  t.2 = p.1 ∧ Holds S s t.1 p.2

/-- `lin c ts` holds `c + Σ κ · x` over the terms' coefficients and values. -/
theorem lin_terms {s : St F} (h : TransparentVmSpec.Inv S s) (c : F.E) {ts : List (V × F.E)}
    {ps : List (F.E × F.E)} (hx : All₂ (TermRel S s) ts ps) :
    Spec S s (TransparentVm.lin c ts) True (Val S s (ps.foldl (fun acc p => acc + p.1 * p.2) c)) := by
  refine value_spec h ?_
  show some (ts.foldl (fun acc t => acc + t.2 * (den S s).x t.1) c) = some _
  congr 1
  induction hx generalizing c with
  | nil => rfl
  | cons h1 _ ih => simp only [List.foldl_cons]; rw [h1.1, h1.2.2]; exact ih _

/-- The inner loop of `reduceRound`: a running product over the registers `ds`. -/
theorem rrInner (dv : Nat → F.E) (ds : List V) (body : Nat → V → VM F (ForInStep V))
    (hbody : ∀ (j : Nat) (acc : V) (a : F.E) (s : St F), TransparentVmSpec.Inv S s →
      Holds S s (ds.getD j 0) (dv j) → Holds S s acc a →
      Spec S s (body j acc) True (fun r s' => ∃ acc', r = ForInStep.yield acc' ∧ Val S s (a * dv j) acc' s')) :
    ∀ (L : List Nat) (acc : V) (a : F.E) (s : St F), TransparentVmSpec.Inv S s →
      (∀ j ∈ L, Holds S s (ds.getD j 0) (dv j)) → Holds S s acc a →
      Spec S s (forIn L acc body) True (Val S s (L.foldl (fun a j => a * dv j) a))
  | [], acc, a, s, hs, _, ha => by
    rw [List.forIn_nil]; exact Spec.pure hs acc ⟨ha, rfl, rfl⟩
  | j :: L, acc, a, s, hs, hds, ha => by
    rw [List.forIn_cons]
    refine Spec.bindT (hbody j acc a s hs (hds j (List.mem_cons_self ..)) ha) ?_
    rintro r s1 hE ⟨acc', rfl, hacc, hcur, hep⟩
    refine (rrInner dv ds body hbody L acc' _ s1 hE.inv
      (fun k hk => (hds k (List.mem_cons_of_mem _ hk)).mono hE) hacc).conseq Iff.rfl ?_
    intro r' s2 _ ⟨hv, hc2, he2⟩
    exact ⟨hv, hc2.trans hcur, he2.trans hep⟩

/-- The outer loop of `reduceRound`: one term per node. `P` is what the body
needs of the state; it must survive extensions. -/
theorem rrOuter (n : Nat) (w num : Nat → F.E) (P : St F → Prop)
    (hP : ∀ (s s' : St F) (c : Prop), Ext S s s' c → P s → P s')
    (body : Nat → List (V × F.E) → VM F (ForInStep (List (V × F.E))))
    (hbody : ∀ (i : Nat) (terms : List (V × F.E)) (s : St F), i < n → TransparentVmSpec.Inv S s → P s →
      Spec S s (body i terms) True
        (fun r s' => ∃ acc, r = ForInStep.yield (terms ++ [(acc, w i)]) ∧ Holds S s' acc (num i) ∧ Same s s')) :
    ∀ (L : List Nat) (terms : List (V × F.E)) (ps : List (F.E × F.E)) (s : St F),
      TransparentVmSpec.Inv S s → P s → (∀ i ∈ L, i < n) → All₂ (TermRel S s) terms ps →
      Spec S s (forIn L terms body) True
        (fun terms' s' => All₂ (TermRel S s') terms' (ps ++ L.map fun i => (w i, num i)) ∧ Same s s')
  | [], terms, ps, s, hs, _, _, ht => by
    rw [List.forIn_nil]
    exact Spec.pure hs terms ⟨by rw [List.map_nil, List.append_nil]; exact ht, rfl, rfl⟩
  | i :: L, terms, ps, s, hs, hf, hL, ht => by
    rw [List.forIn_cons]
    refine Spec.bindT (hbody i terms s (hL i (List.mem_cons_self ..)) hs hf) ?_
    rintro r s1 hE ⟨acc, rfl, hacc, hcur, hep⟩
    have ht1 : All₂ (TermRel S s1) (terms ++ [(acc, w i)]) (ps ++ [(w i, num i)]) :=
      (ht.imp fun _ _ hr => ⟨hr.1, hr.2.mono hE⟩).snoc ⟨rfl, hacc⟩
    refine (rrOuter n w num P hP body hbody L _ _ s1 hE.inv (hP _ _ _ hE hf)
      (fun k hk => hL k (List.mem_cons_of_mem _ hk)) ht1).conseq Iff.rfl ?_
    intro r' s2 _ ⟨hv, hc2, he2⟩
    refine ⟨?_, hc2.trans hcur, he2.trans hep⟩
    rw [List.append_assoc] at hv; exact hv

/-- **`reduceRound`**: on a claim register holding `c`, message registers
holding `ms` (`d ≥ 1` of them) and a challenge register holding `r`, it checks
nothing and returns a register holding `rrVal d c ms r`, which is
`Sumcheck.reduceRound` (`reduceRound_model`). -/
theorem reduceRound_spec {s : St F} (h : TransparentVmSpec.Inv S s) (d : Nat) {claim r : V} {msg : List V}
    {c xr : F.E} {ms : List F.E} (hc : Holds S s claim c) (hmsg : HoldsL S s msg ms)
    (hlen : msg.length = d) (hd : 0 < d) (hr : Holds S s r xr) :
    Spec S s (TransparentVm.reduceRound d claim msg r) True (Val S s (rrVal d c ms xr)) := by
  unfold TransparentVm.reduceRound
  have hm0 : Holds S s (msg.getD 0 0) (ms.getD 0 0) := All₂.getD hmsg 0 0 0 (by omega)
  refine Spec.bindT (add_spec h hc hm0) ?_
  rintro p1 s1 hE1 ⟨hp1, hc1, he1⟩
  have hys1 : HoldsL S s1 ([msg.getD 0 0, p1] ++ msg.drop 1) (rrYs c ms) :=
    .cons (hm0.mono hE1) (.cons hp1 (HoldsL.mono hE1 hmsg).drop1)
  have hylen : ([msg.getD 0 0, p1] ++ msg.drop 1).length = d + 1 := by
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_drop, hlen]; omega
  refine Spec.bindT ((Spec.mapM _ (List.range (d + 1)) (fun j g s' => Holds S s' g (node j + 1 * xr))
    (fun _ s' => Same s1 s' ∧ Holds S s' r xr) (fun _ => True) (fun i g s s' c hE hg => hg.mono hE) ?dstep
    s1 hE1.inv ⟨⟨rfl, rfl⟩, hr.mono hE1⟩).conseq (by simp) fun _ _ _ hq => hq) ?rest
  case dstep =>
    rintro j hj s2 h2 ⟨⟨hc2, he2⟩, hr2⟩
    rw [List.getElem_range]
    refine (lin_spec' h2 (node j) (.cons hr2 .nil)).conseq Iff.rfl ?_
    rintro g s3 hE3 ⟨hg, hc3, he3⟩
    exact ⟨hg, ⟨hc3.trans hc2, he3.trans he2⟩, hr2.mono hE3⟩
  case rest =>
    rintro ds s2 hE2 ⟨hdlen, hds, ⟨hc2, he2⟩, -⟩
    rw [List.length_range] at hdlen
    have hds2 : ∀ j, j < d + 1 → Holds S s2 (ds.getD j 0) (node j + 1 * xr) := by
      intro j hj
      have hj' : j < ds.length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']
      exact hds j hj'
    refine Spec.bindT (rrOuter (d + 1) (fun i => (cachedWeights F d).getD i 0) (rrNum d (rrYs c ms) xr)
      (fun s' => HoldsL S s' ([msg.getD 0 0, p1] ++ msg.drop 1) (rrYs c ms) ∧
        ∀ j, j < d + 1 → Holds S s' (ds.getD j 0) (node j + 1 * xr))
      (fun _ _ _ hE hf => ⟨HoldsL.mono hE hf.1, fun j hj => (hf.2 j hj).mono hE⟩) _ ?obody
      (List.range (d + 1)) [] [] s2 hE2.inv ⟨HoldsL.mono hE2 hys1, hds2⟩
      (fun i hi => List.mem_range.mp hi) .nil) ?fin
    case obody =>
      intro i terms s3 hi h3 ⟨hys3, hds3⟩
      dsimp only
      refine Spec.bindT (rrInner (fun j => node j + 1 * xr) ds _ ?ibody
        ((List.range (d + 1)).filter (· != i)) _ _ s3 h3
        (fun j hj => hds3 j (List.mem_range.mp (List.mem_filter.mp hj).1))
        (All₂.getD hys3 0 0 i (by omega))) ?_
      case ibody =>
        intro j acc a s4 h4 hdj ha
        refine Spec.bindT (mul_spec h4 ha hdj) ?_
        rintro m s5 hE5 hm
        exact Spec.pure hE5.inv _ ⟨m, rfl, hm⟩
      rintro acc s6 hE6 ⟨hacc, hc6, he6⟩
      exact Spec.pure hE6.inv _ ⟨acc, rfl, hacc, hc6, he6⟩
    case fin =>
      rintro terms s7 hE7 ⟨hterms, hc7, he7⟩
      refine (lin_terms hE7.inv 0 hterms).conseq Iff.rfl ?_
      rintro v s8 _ ⟨hv, hc8, he8⟩
      exact ⟨hv, by rw [hc8, hc7, hc2, hc1], by rw [he8, he7, he2, he1]⟩

/-! ## Rounds of any degree -/

theorem All₂.of_index {α β : Type} {R : α → β → Prop} :
    ∀ (gs : List α) (f : Nat → β), (∀ i (hi : i < gs.length), R gs[i] (f i)) →
      All₂ R gs ((List.range gs.length).map f)
  | [], _, _ => .nil
  | g :: gs, f, h => by
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    exact .cons (h 0 (Nat.succ_pos _))
      (All₂.of_index gs (fun i => f (i + 1)) fun i hi => h (i + 1) (Nat.succ_lt_succ hi))

/-- **`recv n`**: the field values at the next `F.words * n` absorbed words. -/
theorem recv_at {s : St F} (h : TransparentVmSpec.Inv S s) (n : Nat) (hn : 0 < n) :
    Spec S s (recv n) True (fun gs s' =>
      HoldsL S s' gs ((List.range n).map fun k => extAt S 0 (s.cur.apos + F.words * k)) ∧ gs.length = n ∧
      s'.cur.apos = s.cur.apos + F.words * n ∧ s'.cur.sblocks = s.cur.sblocks ∧ s'.cur.squeezing = false ∧
      s'.epos = s.epos) := by
  unfold recv
  refine (Spec.mapM _ (List.range n) (fun k g s' => Holds S s' g (extAt S 0 (s.cur.apos + F.words * k)))
    (fun k s' => s'.cur.apos = s.cur.apos + F.words * k ∧ s'.cur.sblocks = s.cur.sblocks ∧
      (0 < k → s'.cur.squeezing = false) ∧ s'.epos = s.epos) (fun _ => True)
    (fun i g s s' c hE hg => hg.mono hE) ?_ s h ⟨rfl, rfl, fun h0 => absurd h0 (Nat.lt_irrefl 0), rfl⟩).conseq
    (by simp) ?_
  · rintro k hk s1 h1 ⟨ha, hb, -, he⟩
    refine (recv1_at h1).conseq Iff.rfl ?_
    rintro g s2 _ ⟨hg, ha2, hb2, hq2, he2⟩
    exact ⟨by rw [← ha]; exact hg, by rw [ha2, ha, Nat.mul_succ, Nat.add_assoc], hb2.trans hb, fun _ => hq2, he2.trans he⟩
  · rintro gs s' _ ⟨hl, hP, ha, hb, hq, he⟩
    rw [List.length_range] at hl ha
    exact ⟨hl ▸ All₂.of_index gs _ hP, hl, ha, hb, hq (by rw [List.length_range]; exact hn), he⟩

/-- The message of round `i`: `d` field values from absorbed word `a + w d i`, `w = F.words`. -/
def rndMsg (S : Streams) (a d i : Nat) : List F.E :=
  (List.range d).map fun k => extAt S 0 (a + F.words * d * i + F.words * k)

/-- The claim after `i` rounds of degree `d`. -/
def rndClaim (S : Streams) (a b d : Nat) (x : F.E) : Nat → F.E
  | 0 => x
  | i + 1 => rrVal d (rndClaim S a b d x i) (rndMsg S a d i) (roundCh S b i)

/-- **`verifyRounds`.** From a position with `a` absorbed words and `b`
drawn-from calls, `vars` rounds of degree `d ≥ 1` on a claim register holding
`x` check nothing and return the challenges and the reduced claim. -/
theorem roundsSteps_spec [OneBlock F] {s : St F} (h : TransparentVmSpec.Inv S s) {claim : V} {x : F.E}
    (hc : Holds S s claim x) (vars d : Nat) (hd : 0 < d) :
    Spec S s (TransparentVm.roundsSteps claim vars d) True (fun r s' =>
      HoldsL S s' r.1 ((List.range vars).map (roundCh S s.cur.sblocks)) ∧
      Holds S s' r.2 (rndClaim S s.cur.apos s.cur.sblocks d x vars) ∧
      s'.cur.apos = s.cur.apos + F.words * d * vars ∧ s'.cur.sblocks = s.cur.sblocks + vars ∧
      (0 < vars → s'.cur.squeezing = true) ∧ (vars = 0 → s'.cur = s.cur) ∧ s'.epos = s.epos) := by
  unfold TransparentVm.roundsSteps
  refine Spec.bindT ((Spec.forIn _ (List.range vars) (fun i g s' =>
      Holds S s' g.1 (rndClaim S s.cur.apos s.cur.sblocks d x i) ∧
      HoldsL S s' g.2 ((List.range i).map (roundCh S s.cur.sblocks)) ∧
      s'.cur.apos = s.cur.apos + F.words * d * i ∧ s'.cur.sblocks = s.cur.sblocks + i ∧
      (0 < i → s'.cur.squeezing = true) ∧ (i = 0 → s'.cur = s.cur) ∧ s'.epos = s.epos)
    (fun _ => True) ?step (claim, []) s h
    ⟨hc, All₂.nil, rfl, rfl, fun h0 => absurd h0 (Nat.lt_irrefl 0), fun _ => rfl, rfl⟩).conseq
    (by simp) fun _ _ _ hq => hq) ?fin
  case fin =>
    rintro ⟨cl, pt⟩ s1 hE hI
    rw [List.length_range] at hI
    exact Spec.pure hE.inv _ ⟨hI.2.1, hI.1, hI.2.2⟩
  case step =>
    rintro i hi ⟨cl, pt⟩ s1 h1 ⟨hcl, hpt, ha, hb, -, -, he⟩
    refine Spec.bindT (recv_at h1 d hd) ?_
    rintro msg s2 hE2 ⟨hmsg, hml, ha2, hb2, hq2, he2⟩
    refine Spec.bindT (challenge_at hE2.inv hq2) ?_
    rintro r s3 hE3 ⟨hr, ha3, hb3, hq3, he3⟩
    refine Spec.bindT (reduceRound_spec hE3.inv d ((hcl.mono hE2).mono hE3) (HoldsL.mono hE3 hmsg) hml hd hr) ?_
    rintro cl' s4 hE4 ⟨hcl', hc4, he4⟩
    refine Spec.pure hE4.inv _ ⟨(cl', pt ++ [r]), rfl, ?_, ?_, ?_, ?_, fun _ => by rw [hc4, hq3],
      fun h0 => absurd h0 (Nat.succ_ne_zero i), by rw [he4, he3, he2, he]⟩
    · have e : rndClaim S s.cur.apos s.cur.sblocks d x (i + 1) =
          rrVal d (rndClaim S s.cur.apos s.cur.sblocks d x i)
            ((List.range d).map fun k => extAt S 0 (s1.cur.apos + F.words * k)) (extAt S 1 (17 * s2.cur.sblocks)) := by
        rw [rndClaim, rndMsg, roundCh, hb2, hb, ha]
      rw [e]; exact hcl'
    · have hpt4 := ((HoldsL.mono hE2 hpt |> HoldsL.mono hE3) |> HoldsL.mono hE4)
      rw [List.range_succ, List.map_append]
      refine All₂.snoc hpt4 ?_
      show Holds S s4 r (extAt S 1 (17 * (s.cur.sblocks + i)))
      rw [← hb, ← hb2]; exact hr.mono hE4
    · rw [hc4, ha3, ha2, ha, Nat.mul_succ]; omega
    · rw [hc4, hb3, hb2, hb]; omega

theorem verifyRounds_spec [OneBlock F] {s : St F} (h : TransparentVmSpec.Inv S s) {claim : V} {x : F.E}
    (hc : Holds S s claim x) (vars d : Nat) (hd : 0 < d) :
    Spec S s (TransparentVm.verifyRounds claim vars d) True (fun r s' =>
      HoldsL S s' r.1 ((List.range vars).map (roundCh S s.cur.sblocks)) ∧
      Holds S s' r.2 (rndClaim S s.cur.apos s.cur.sblocks d x vars) ∧
      s'.cur.apos = s.cur.apos + F.words * d * vars ∧ s'.cur.sblocks = s.cur.sblocks + vars ∧
      (0 < vars → s'.cur.squeezing = true) ∧ (vars = 0 → s'.cur = s.cur) ∧ s'.epos = s.epos) :=
  marked_spec _ _ _ _ (roundsSteps_spec h hc vars d hd) fun _ _ _ h => h

theorem rounds_snoc (d : Nat) (ch : Nat → F.E) :
    ∀ (l : List (List F.E)) (pos : Nat) (claim : F.E) (m : List F.E),
      Sumcheck.rounds node F.inv d ch pos claim (l ++ [m]) =
        (Sumcheck.rounds node F.inv d ch pos claim l).bind fun c =>
          Sumcheck.reduceRound node F.inv c m d (ch (pos + l.length))
  | [], pos, claim, m => by
    show (Sumcheck.reduceRound node F.inv claim m d (ch pos)).bind (fun next => some next) =
      Sumcheck.reduceRound node F.inv claim m d (ch pos)
    cases Sumcheck.reduceRound node F.inv claim m d (ch pos) <;> rfl
  | m0 :: l, pos, claim, m => by
    show (Sumcheck.reduceRound node F.inv claim m0 d (ch pos)).bind
        (fun next => Sumcheck.rounds node F.inv d ch (pos + 1) next (l ++ [m])) =
      ((Sumcheck.reduceRound node F.inv claim m0 d (ch pos)).bind fun next =>
        Sumcheck.rounds node F.inv d ch (pos + 1) next l).bind _
    cases Sumcheck.reduceRound node F.inv claim m0 d (ch pos) with
    | none => rfl
    | some next =>
      simp only [Option.bind_some]
      rw [rounds_snoc d ch l (pos + 1) next m, List.length_cons,
        show pos + 1 + l.length = pos + (l.length + 1) by omega]

/-- **The registers of `verifyRounds` hold `Sumcheck.verifyRounds`** (Rust
`hidden::verify_rounds` in the transparent mode) on the messages `rndMsg` and
the challenges `roundCh`, for a degree `1 ≤ d < 2 ^ 64`. -/
theorem rounds_model (a b d : Nat) (hd : 0 < d) (hd64 : d < 2 ^ 64) (x : F.E) (vars : Nat) :
    Sumcheck.verifyRounds node F.inv x ((List.range vars).map (rndMsg S a d)) vars d (roundCh S b) 0 =
      some ((List.range vars).map (roundCh S b), rndClaim S a b d x vars) := by
  have hq : ∀ n, Sumcheck.rounds node F.inv d (roundCh S b) 0 x ((List.range n).map (rndMsg S a d)) =
      some (rndClaim S a b d x n) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, rounds_snoc, ih]
      simp only [Option.bind_some, List.length_map, List.length_range, Nat.zero_add]
      rw [reduceRound_model d hd hd64 _ _ (by simp [rndMsg]) _]
      rfl
  simp [Sumcheck.verifyRounds, hq]

#assert_std_axioms verifyQuadRounds_spec quadRounds_model eqEval_spec reduceRound_model reduceRound_spec
  verifyRounds_spec rounds_model

end PanZk.Zkvm.TransparentVmSumcheck
