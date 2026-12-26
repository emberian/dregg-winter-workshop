-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentIntMul
import Dsig.Tooth
import PanZk.Zkvm.TransparentClosingTiling
import Dsig.Piop.PointerLinkRust
import Dsig.Verifier.IntMulCSound
import Dsig.Verifier.IntMulCDyn

/-! # What the integer products' verifier computes

Of the parts of `TransparentIntMul.verify` that are not the receiver's own sums, that they are equal to them:

* `cubicRounds_spec`: the registers of `cubicRounds` hold the challenges and the claim that the receiver's degree-three rounds
  (`Dsig.Spine.IntMulSound.scRunC`, `[c0, c2, c3]` with the linear coefficient made from the claim) leave on the messages and draws
  at those places of the transcript;
* `rows_weight`: the segment's weight of one word of every row, `Σ_x eq(r, x) eq(ρ_w, 4 x + k)`, is `eq(r, ρ_w's upper coordinates)`
  times `eq(ρ_w's lower two, k)`, for any number of rows;
* `basis_fold`: the mask's weight of the 64 bits of a word after `t` squarings, `Σ_j eq(θ, j) (Y^u X^j)^(2^t)`, is
  `Y^(u 2^t) Π_b (1 + θ_b (1 + X^(2^(t + b))))`, which `fold` holds (`fold_spec`); bit `64 u + j` of a value is `Y^u X^j`
  (`basis_words_192`, `basis_words_320`);
* `columns_fold`: over the whole cube `eq` sums to one, so the columns' claim is `Σ_i eq(ρ, i) s_i` and the root's claim, with no
  constant. -/

namespace PanZk.Zkvm.TransparentIntMul

open PanZk.Zkvm.TransparentRun PanZk.Zkvm.TransparentVm PanZk.Zkvm.TransparentVmSpec PanZk.Zkvm.TransparentVmSumcheck
open Dsig.BinField Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false

variable {F : ChallengeField} {S : Streams}

/-! ## Rounds of degree three -/

/-- The next claim of a round `[c0, c2, c3]` at the challenge `r`. -/
def cubicNext (x c0 c2 c3 r : F.E) : F.E := c0 + (x + c2 + c3 + (c2 + c3 * r) * r) * r

/-- It is the receiver's: the value at `r` of the polynomial that has the sent coefficients and, at `0` and `1`, the claim for a sum. -/
theorem cubicNext_eq (x c0 c2 c3 r : F.E) :
    cubicNext x c0 c2 c3 r = UniPoly.eval ⟨Dsig.Spine.IntMulSound.roundCoeffs 3 x [c0, c2, c3]⟩ r := by
  show _ = c0 + r * ((x - c0 - c0 - c2 - c3) + r * (c2 + r * (c3 + r * 0)))
  unfold cubicNext
  grind

/-- The claim after `i` rounds whose messages are the values at absorbed words `a + 3 w j`, `w = F.words`, and the two after it, and
whose challenges are those of the drawn-from calls `b + j`. -/
def cubicClaim (S : Streams) (a b : Nat) (x : F.E) : Nat → F.E
  | 0 => x
  | i + 1 => cubicNext (cubicClaim S a b x i) (extAt S 0 (a + 3 * F.words * i)) (extAt S 0 (a + 3 * F.words * i + F.words))
      (extAt S 0 (a + 3 * F.words * i + 2 * F.words)) (roundCh S b i)

/-- The receiver's message after a prefix of challenge draws. Three field elements
are read from the transcript for every challenge already drawn. -/
def cubicMessage (S : Streams) (a : Nat) (pref : List F.E) : List F.E :=
  let off := a + 3 * F.words * pref.length
  [extAt S 0 off, extAt S 0 (off + F.words), extAt S 0 (off + 2 * F.words)]

/-- The claim after every prefix is the receiver's compressed run over exactly that prefix. -/
theorem cubicClaim_eq_scRunC (S : Streams) (a b : Nat) (x : F.E) (n : Nat) :
    cubicClaim S a b x n =
      Dsig.Spine.IntMulSound.scRunC (cubicMessage S a) 3 [] x ((List.range n).map (roundCh S b)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cubicClaim, cubicNext_eq, ih, List.range_succ, List.map_append, List.map_singleton,
      Dsig.Spine.IntMulSound.scRunC_snoc, List.nil_append]
    simp only [cubicMessage, List.length_map, List.length_range]

/-- Replacing the receiver's claim by any other value fails at the corresponding prefix. -/
#tooth tooth_cubicClaim : ∀ (S : Streams) (a b : Nat) (x y : F.E) (n : Nat),
    y ≠ Dsig.Spine.IntMulSound.scRunC (cubicMessage S a) 3 [] x ((List.range n).map (roundCh S b)) →
    y ≠ cubicClaim S a b x n := by
  intro S a b x y n h
  rwa [cubicClaim_eq_scRunC]

/-- **`cubicRounds`** checks nothing and leaves the challenges and the claim after its rounds. -/
theorem cubicRounds_spec [OneBlock F] {s : St F} (h : Inv S s) {claim : V} {x : F.E} (hc : Holds S s claim x) (vars : Nat) :
    Spec S s (cubicRounds claim vars) True (fun r s' =>
      HoldsL S s' r.1 ((List.range vars).map (roundCh S s.cur.sblocks)) ∧
      Holds S s' r.2 (Dsig.Spine.IntMulSound.scRunC (cubicMessage S s.cur.apos) 3 [] x
        ((List.range vars).map (roundCh S s.cur.sblocks))) ∧
      s'.cur.apos = s.cur.apos + 3 * F.words * vars ∧ s'.cur.sblocks = s.cur.sblocks + vars ∧
      (0 < vars → s'.cur.squeezing = true) ∧ (vars = 0 → s'.cur = s.cur) ∧ s'.epos = s.epos) := by
  unfold cubicRounds
  refine Spec.bindT ((Spec.forIn _ (List.range vars) (fun i g s' =>
      Holds S s' g.1 (cubicClaim S s.cur.apos s.cur.sblocks x i) ∧
      HoldsL S s' g.2 ((List.range i).map (roundCh S s.cur.sblocks)) ∧
      s'.cur.apos = s.cur.apos + 3 * F.words * i ∧ s'.cur.sblocks = s.cur.sblocks + i ∧
      (0 < i → s'.cur.squeezing = true) ∧ (i = 0 → s'.cur = s.cur) ∧ s'.epos = s.epos)
    (fun _ => True) ?step (claim, []) s h ⟨hc, All₂.nil, rfl, rfl, fun h0 => absurd h0 (Nat.lt_irrefl 0), fun _ => rfl, rfl⟩).conseq
    (by simp) fun _ _ _ hq => hq) ?fin
  case fin =>
    rintro ⟨cl, pt⟩ s1 hE hI
    rw [List.length_range] at hI
    exact Spec.pure hE.inv _ ⟨hI.2.1, by rw [← cubicClaim_eq_scRunC]; exact hI.1, hI.2.2⟩
  case step =>
    rintro i hi ⟨cl, pt⟩ s1 h1 ⟨hcl, hpt, ha, hb, -, -, he⟩
    refine Spec.bindT (recv1_at h1) ?_
    rintro c0 s2 hE2 ⟨hc0, ha2, hb2, -, he2⟩
    refine Spec.bindT (recv1_at hE2.inv) ?_
    rintro c2 s3 hE3 ⟨hc2, ha3, hb3, -, he3⟩
    refine Spec.bindT (recv1_at hE3.inv) ?_
    rintro c3 s4 hE4 ⟨hc3, ha4, hb4, hq4, he4⟩
    refine Spec.bindT (challenge_at hE4.inv hq4) ?_
    rintro r s5 hE5 ⟨hr, ha5, hb5, hq5, he5⟩
    have hcl5 := (((hcl.mono hE2).mono hE3).mono hE4).mono hE5
    have hc05 := ((hc0.mono hE3).mono hE4).mono hE5
    have hc25 := (hc2.mono hE4).mono hE5
    have hc35 := hc3.mono hE5
    refine Spec.bindT (mul_spec hE5.inv hc35 hr) ?_
    rintro m s6 hE6 ⟨hm, hcur6, he6⟩
    refine Spec.bindT (lin_spec' hE6.inv 0 (.cons (hc25.mono hE6) (.cons hm .nil))) ?_
    rintro high s7 hE7 ⟨hhigh, hcur7, he7⟩
    have hE57 := hE6.trans hE7
    refine Spec.bindT (mul_spec hE7.inv hhigh (hr.mono hE57)) ?_
    rintro m2 s8 hE8 ⟨hm2, hcur8, he8⟩
    have hE58 := hE57.trans hE8
    refine Spec.bindT (lin_spec' hE8.inv 0 (.cons (hcl5.mono hE58) (.cons (hc25.mono hE58) (.cons (hc35.mono hE58)
      (.cons hm2 .nil))))) ?_
    rintro inner s9 hE9 ⟨hin, hcur9, he9⟩
    have hE59 := hE58.trans hE9
    refine Spec.bindT (mul_spec hE9.inv hin (hr.mono hE59)) ?_
    rintro m3 s10 hE10 ⟨hm3, hcur10, he10⟩
    have hE510 := hE59.trans hE10
    refine Spec.bindT (add_spec hE10.inv (hc05.mono hE510) hm3) ?_
    rintro cl' s11 hE11 ⟨hcl', hcur11, he11⟩
    have hE511 := hE510.trans hE11
    have hcur : s11.cur = s5.cur := by rw [hcur11, hcur10, hcur9, hcur8, hcur7, hcur6]
    refine Spec.pure hE11.inv _ ⟨(cl', pt ++ [r]), rfl, ?_, ?_, ?_, ?_, fun _ => by rw [hcur, hq5],
      fun h0 => absurd h0 (Nat.succ_ne_zero i), by rw [he11, he10, he9, he8, he7, he6, he5, he4, he3, he2, he]⟩
    · refine ⟨hcl'.1, hcl'.2.trans ?_⟩
      simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]
      rw [cubicClaim, cubicNext, roundCh, ← ha, ← hb, ← hb2, ← hb3, ← hb4,
        show s1.cur.apos + F.words = s2.cur.apos from ha2.symm,
        show s1.cur.apos + 2 * F.words = s3.cur.apos by rw [ha3, ha2]; omega]
      grind
    · have hpt11 := HoldsL.mono hE511 ((((hpt.mono hE2).mono hE3).mono hE4).mono hE5)
      rw [List.range_succ, List.map_append]
      refine hpt11.snoc ?_
      show Holds S s11 r (extAt S 1 (17 * (s.cur.sblocks + i)))
      rw [← hb, ← hb2, ← hb3, ← hb4]; exact hr.mono hE511
    · rw [hcur, ha5, ha4, ha3, ha2, ha, Nat.mul_succ]; omega
    · rw [hcur, hb5, hb4, hb3, hb2, hb]; omega

/-! ## Public weights -/

/-- **Rows cost nothing.** Row `x` is the words `4 x + k`, so the segment's weight of word `k` of every row is one product of `eq`s
of coordinates. -/
theorem rows_weight (r lo hi : List F.E) (hlo : lo.length = 2) (hr : r.length = hi.length) (k : Nat) (hk : k < 4) :
    sumTo (fun x => CommRingOps.mul (eqTab r x) (eqTab (lo ++ hi) (4 * x + k))) (2 ^ r.length) =
      CommRingOps.mul (eqPoints r hi) (eqTab lo k) := by
  have h := Dsig.Verifier.IntMulCSound.strided_rows r [] lo hi [] r.length 2 0 1 1 (fun _ => one) (fun _ _ => k) rfl hr.symm hlo
    (fun _ _ _ _ => hk)
  simp only [sumTo, eqTab, one_mul, zero_add, List.append_nil, Nat.zero_mul, Nat.zero_add] at h
  rw [h]
  exact sumTo_congr _ fun x _ => by rw [Nat.mul_comm 4 x]

/-- `Π_b (1 + θ_b (1 + z^(2^b)))`. -/
def wordFold : List F.E → F.E → F.E
  | [], _ => 1
  | x :: xs, z => (1 + x * (1 + z)) * wordFold xs (z * z)

theorem mle_powers : ∀ (θ : List F.E) (z c : F.E), mle (fun j => c * z ^ j) θ = c * wordFold θ z
  | [], z, c => by
    show c * z ^ 0 = c * 1
    rw [Lean.Grind.Semiring.pow_zero]
  | x :: xs, z, c => by
    have step : foldLow (fun j => c * z ^ j) x = fun j => (c * (1 + x * (1 + z))) * (z * z) ^ j := by
      funext j
      have hp : (z * z) ^ j = z ^ (2 * j) := npow_mul_self z j
      have hs : z ^ (2 * j + 1) = z ^ (2 * j) * z := Lean.Grind.Semiring.pow_succ z (2 * j)
      rw [hp]
      show c * z ^ (2 * j) + x * (c * z ^ (2 * j + 1) - c * z ^ (2 * j)) = _
      rw [hs]
      grind
    show mle (foldLow (fun j => c * z ^ j) x) xs = _
    rw [step, mle_powers xs (z * z)]
    show _ = c * ((1 + x * (1 + z)) * wordFold xs (z * z))
    grind

/-- **The mask's weight of a word.** `Σ_j eq(θ, j) (c z^j)` over the cube of `θ` is `c` and a product over its coordinates. For bit
`64 u + j` of a value squared `t` times, `c = Y^(u 2^t)` and `z = X^(2^t)`. -/
theorem basis_fold (θ : List F.E) (z c : F.E) :
    sumTo (fun j => CommRingOps.mul (eqTab θ j) (c * z ^ j)) (2 ^ θ.length) = c * wordFold θ z := by
  rw [sum_eq_mul_eq_mle, mle_powers]

theorem squares_getD : ∀ (n i : Nat) (x : F.E), i < n → (squares x n).getD i 0 = sqIter x i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, _, _ => rfl
  | n + 1, i + 1, x, h => squares_getD n i (x * x) (Nat.lt_of_succ_lt_succ h)

theorem foldFactors_spec (t : Nat) : ∀ (xs : List V) (vs : List F.E) (b : Nat) (s : St F), Inv S s → HoldsL S s xs vs →
    t + b + xs.length ≤ 70 →
    Spec S s ((xs.zipIdx b).mapM fun (x, b) => lin 1 [(x, 1 + (xPow F).getD (t + b) 0)]) True (fun fs s' =>
      (∃ es, HoldsL S s' fs es ∧ TransparentClosingTiling.prodL es = wordFold vs (sqIter (F.base 2) (t + b))) ∧ Same s s')
  | [], _, b, s, h, hx, _ => by
    cases hx
    rw [List.zipIdx_nil, List.mapM_nil]
    exact Spec.pure h _ ⟨⟨[], .nil, rfl⟩, rfl, rfl⟩
  | x :: xs, _, b, s, h, hx, hb => by
    cases hx with
    | cons hx1 hxs =>
    rename_i v vs
    rw [List.length_cons] at hb
    rw [List.zipIdx_cons, List.mapM_cons]
    refine Spec.bindT (lin_spec' h 1 (.cons hx1 .nil)) ?_
    rintro f s1 hE ⟨hf, hc1, he1⟩
    refine Spec.bindT (foldFactors_spec t xs vs (b + 1) s1 hE.inv (HoldsL.mono hE hxs) (by omega)) ?_
    rintro fs s2 hE2 ⟨⟨es, hes, hp⟩, hc2, he2⟩
    refine Spec.pure hE2.inv _ ⟨⟨_ :: es, .cons (hf.mono hE2) hes, ?_⟩, hc2.trans hc1, he2.trans he1⟩
    simp only [List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]
    show _ * TransparentClosingTiling.prodL es = (1 + v * (1 + sqIter (F.base 2) (t + b))) *
      wordFold vs (sqIter (F.base 2) (t + b) * sqIter (F.base 2) (t + b))
    rw [hp, xPow, squares_getD 70 (t + b) _ (by omega), ← Nat.add_assoc, Dsig.Verifier.IntMulCSound.sqIter_succ']
    show (1 + (1 + _) * v) * wordFold vs (_ * _) = _
    grind

/-- **`fold`** checks nothing and holds the product of `basis_fold` at `z = X^(2^t)`. -/
theorem fold_spec {s : St F} (h : Inv S s) {theta : List V} {θ : List F.E} (hθ : HoldsL S s theta θ) (t : Nat)
    (ht : t + theta.length ≤ 70) : Spec S s (fold theta t) True (Val S s (wordFold θ (sqIter (F.base 2) t))) := by
  unfold fold
  refine Spec.bindT (foldFactors_spec t theta θ 0 s h hθ (by omega)) ?_
  rintro fs s1 hE ⟨⟨es, hes, hp⟩, hc1, he1⟩
  refine (TransparentClosingTiling.prod_spec hE.inv hes).conseq Iff.rfl ?_
  rintro v s2 _ ⟨hv, hc2, he2⟩
  exact ⟨by rw [hp] at hv; exact hv, hc2.trans hc1, he2.trans he1⟩

/-- The columns' claim: `eq` sums to one over the whole cube, so the ones that the receiver adds to every column and to the root's
claim are gone. -/
theorem columns_fold (ρ : List F.E) (v : F.E) (s : Nat → F.E) :
    (v + 1) + sumTo (fun i => CommRingOps.mul (eqTab ρ i) (CommRingOps.add (s i) one)) (2 ^ ρ.length) =
      v + sumTo (fun i => CommRingOps.mul (eqTab ρ i) (s i)) (2 ^ ρ.length) := by
  have e : sumTo (fun i => CommRingOps.mul (eqTab ρ i) (CommRingOps.add (s i) one)) (2 ^ ρ.length) =
      CommRingOps.add (sumTo (fun i => CommRingOps.mul (eqTab ρ i) (s i)) (2 ^ ρ.length)) (sumTo (fun i => eqTab ρ i) (2 ^ ρ.length)) := by
    rw [← sumTo_add]
    exact sumTo_congr _ fun i _ => by rw [left_distrib, mul_one]
  rw [e, Dsig.Piop.PointerLink.sumTo_eqTab_one]
  show (v + 1) + (_ + 1) = v + _
  grind

#assert_std_axioms cubicNext_eq cubicClaim_eq_scRunC tooth_cubicClaim cubicRounds_spec rows_weight basis_fold fold_spec columns_fold

end PanZk.Zkvm.TransparentIntMul
