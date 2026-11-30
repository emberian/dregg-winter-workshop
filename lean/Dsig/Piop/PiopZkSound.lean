/-
# `Dsig.Piop.PiopZkSound` — soundness of the hiding-mode verifier, piece by piece

The hiding mode (`Dsig.Piop.ZkVerifier.verifyZk`) runs every sum-check Libra-masked: the prover
sends `S_G`, the verifier draws `rho`, and the sum-check runs on `F + rho G` from the claim
`rho S_G`, where `G = Σ_i g_i(X_i)` is a committed mask (one univariate polynomial per round).
At the end the verifier receives `g_i(r_i)` (claims on the mask commitment) and compares
`reduced - rho Σ g_i(r_i)` with `F(r)`.

## 1. The masked sum-check

`masked_sumcheck_sound`: if `Σ_cube F ≠ 0`, then for any `S_G` and any round strategy, the
`(rho, r)` on which the masked sum-check ends with `reduced - rho Σ g_i(r_i) = F(r)` (the mask
values true) number at most `1 + N · D` of `|S|`: one `rho` makes the masked claim true
(`rho (S_G - Σ_cube G) = Σ_cube F` is linear in `rho`, and `S_G` is sent before `rho`), and off
it the sum-check of `F + rho G` against a false claim is sound with degree `D` per round.
-/
import Dsig.Piop.PiopSound
import Dsig.Piop.PiopZkVerifier
import Dsig.Piop.TwistWideTerms
import Dsig.Piop.TwistFirstCycle

namespace Dsig.Piop.ZkSound

open Dsig.Ir Dsig.Piop.Twist Dsig.Piop.Verifier Dsig.Piop.ZkVerifier CommRingOps LawfulCommRing

set_option autoImplicit false
set_option linter.unusedSectionVars false

section Mask

variable {F : Type} [LawfulField F] [DecidableEq F]

/-- The table of variable `i`: `x ↦` bit `i` of `x`. -/
def bitTab (i : Nat) : Nat → F := fun x => bitVal (x.testBit i)

theorem foldLow_bitTab_zero (r : F) : foldLow (bitTab 0) r = fun _ => r := by
  funext j
  unfold foldLow bitTab
  have e0 : (2 * j).testBit 0 = false := by simp [Nat.testBit_zero]
  have e1 : (2 * j + 1).testBit 0 = true := by simp [Nat.testBit_zero]
  rw [e0, e1]
  simp only [bitVal, Bool.false_eq_true, ite_false, ite_true]
  rw [sub_zero, mul_one, zero_add]

theorem foldLow_bitTab_succ (i : Nat) (r : F) : foldLow (bitTab (i + 1)) r = bitTab i := by
  funext j
  unfold foldLow bitTab
  have e0 : (2 * j).testBit (i + 1) = j.testBit i := by
    rw [Nat.testBit_succ]; congr 1; omega
  have e1 : (2 * j + 1).testBit (i + 1) = j.testBit i := by
    rw [Nat.testBit_succ]; congr 1; omega
  rw [e0, e1, sub_self, mul_zero, add_zero]

/-- **The extension of a coordinate is the coordinate.** -/
theorem mle_bitTab : ∀ (rs : List F) (i : Nat), i < rs.length → mle (bitTab i) rs = rs.getD i zero
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | r :: rs, 0, _ => by
    show mle (foldLow (bitTab 0) r) rs = r
    rw [foldLow_bitTab_zero, mle_const]
  | r :: rs, i + 1, h => by
    show mle (foldLow (bitTab (i + 1)) r) rs = rs.getD i zero
    rw [foldLow_bitTab_succ]
    exact mle_bitTab rs i (by simp at h; omega)

/-- Every term of `ts` with one more factor `f`. -/
def prependF (f : Factor F) (ts : List (Term F)) : List (Term F) := ts.map (fun t => (t.1, f :: t.2))

/-- `Σ_u c_u f^u` as terms (`c_u` the coefficients, low first). -/
def polyTerms (f : Factor F) : List F → List (Term F)
  | [] => []
  | c :: cs => (c, []) :: prependF f (polyTerms f cs)

theorem evalMle_prependF (f : Factor F) (rs : List F) :
    ∀ ts : List (Term F), evalMle (prependF f ts) rs = mul (mle f.tab rs) (evalMle ts rs)
  | [] => (mul_zero _).symm
  | t :: ts => by
    show add (mul t.1 (mul (mle f.tab rs) (prodMle t.2 rs))) (evalMle (prependF f ts) rs)
      = mul (mle f.tab rs) (add (mul t.1 (prodMle t.2 rs)) (evalMle ts rs))
    rw [evalMle_prependF f rs ts, left_distrib, ← mul_assoc, ← mul_assoc, mul_comm t.1 (mle f.tab rs)]

theorem evalMle_polyTerms (f : Factor F) (rs : List F) :
    ∀ cs : List F, evalMle (polyTerms f cs) rs = UniPoly.evalCoeffs cs (mle f.tab rs)
  | [] => rfl
  | c :: cs => by
    show add (mul c one) (evalMle (prependF f (polyTerms f cs)) rs)
      = add c (mul (mle f.tab rs) (UniPoly.evalCoeffs cs (mle f.tab rs)))
    rw [mul_one, evalMle_prependF, evalMle_polyTerms f rs cs]

theorem polyTerms_len (f : Factor F) :
    ∀ cs : List F, ∀ t ∈ polyTerms f cs, t.2.length + 1 ≤ cs.length
  | [], _, h => by cases h
  | c :: cs, t, h => by
    simp only [polyTerms, prependF, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨t', ht', rfl⟩
    · simp
    · have := polyTerms_len f cs t' ht'
      simp only [List.length_cons]
      omega

theorem polyTerms_factors (f : Factor F) :
    ∀ cs : List F, ∀ t ∈ polyTerms f cs, ∀ g ∈ t.2, g = f
  | [], _, h => by cases h
  | c :: cs, t, h => by
    simp only [polyTerms, prependF, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨t', ht', rfl⟩
    · intro g hg; cases hg
    · intro g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · rfl
      · exact polyTerms_factors f cs t' ht' g hg

/-- Every coefficient scaled by `rho`. -/
def scaleT (rho : F) (ts : List (Term F)) : List (Term F) := ts.map (fun t => (mul rho t.1, t.2))

theorem evalTerms_scaleT (rho : F) (x : Nat) :
    ∀ ts : List (Term F), evalTerms (scaleT rho ts) x = mul rho (evalTerms ts x)
  | [] => (mul_zero _).symm
  | t :: ts => by
    show add (mul (mul rho t.1) (prodAt t.2 x)) (evalTerms (scaleT rho ts) x)
      = mul rho (add (mul t.1 (prodAt t.2 x)) (evalTerms ts x))
    rw [evalTerms_scaleT rho x ts, left_distrib, mul_assoc]

theorem evalMle_scaleT (rho : F) (rs : List F) :
    ∀ ts : List (Term F), evalMle (scaleT rho ts) rs = mul rho (evalMle ts rs)
  | [] => (mul_zero _).symm
  | t :: ts => by
    show add (mul (mul rho t.1) (prodMle t.2 rs)) (evalMle (scaleT rho ts) rs)
      = mul rho (add (mul t.1 (prodMle t.2 rs)) (evalMle ts rs))
    rw [evalMle_scaleT rho rs ts, left_distrib, mul_assoc]

theorem cubeSum_scaleT (rho : F) (ts : List (Term F)) (m : Nat) :
    cubeSum (scaleT rho ts) m = mul rho (cubeSum ts m) := by
  unfold cubeSum
  rw [← Dsig.Piop.Twist.sumTo_mul_left]
  exact sumTo_congr _ (fun x _ => evalTerms_scaleT rho x ts)

/-- **The Libra mask `G = Σ_i g_i(X_i)`** as terms, `g_i` on variable `i0 + i`. -/
def maskTerms : List (UniPoly F) → Nat → List (Term F)
  | [], _ => []
  | q :: gq, i => polyTerms (Factor.full (bitTab i)) q.coeffs ++ maskTerms gq (i + 1)

/-- `Σ_i g_i(r_{i0 + i})`. -/
def maskVal : List (UniPoly F) → Nat → List F → F
  | [], _, _ => zero
  | q :: gq, i, rs => add (q.eval (rs.getD i zero)) (maskVal gq (i + 1) rs)

theorem evalMle_maskTerms (rs : List F) :
    ∀ (gq : List (UniPoly F)) (i : Nat), i + gq.length ≤ rs.length →
      evalMle (maskTerms gq i) rs = maskVal gq i rs
  | [], _, _ => rfl
  | q :: gq, i, h => by
    simp only [List.length_cons] at h
    show evalMle (polyTerms _ q.coeffs ++ maskTerms gq (i + 1)) rs = add _ _
    rw [evalMle_append, evalMle_polyTerms, evalMle_maskTerms rs gq (i + 1) (by omega)]
    show add (UniPoly.evalCoeffs q.coeffs (mle (bitTab i) rs)) _ = _
    rw [mle_bitTab rs i (by omega)]
    rfl

theorem maskTerms_valid : ∀ (gq : List (UniPoly F)) (i : Nat), TermsValid (maskTerms gq i)
  | [], _ => fun _ h => by cases h
  | q :: gq, i => by
    intro t ht f hf
    rcases List.mem_append.mp ht with ht | ht
    · rw [polyTerms_factors _ q.coeffs t ht f hf]; exact Factor.full_valid _
    · exact maskTerms_valid gq (i + 1) t ht f hf

theorem maskTerms_deg (D : Nat) :
    ∀ (gq : List (UniPoly F)), (∀ q ∈ gq, q.coeffs.length ≤ D + 1) → ∀ (i : Nat),
      ∀ t ∈ maskTerms gq i, ∀ j, termDeg t j ≤ D
  | [], _, _, _, h => by cases h
  | q :: gq, hq, i, t, ht => by
    intro j
    rcases List.mem_append.mp ht with ht | ht
    · have hl := polyTerms_len _ q.coeffs t ht
      have hq' := hq q (List.mem_cons_self ..)
      exact Nat.le_trans (List.length_filter_le _ _) (by omega)
    · exact maskTerms_deg D gq (fun q' h => hq q' (List.mem_cons_of_mem _ h)) (i + 1) t ht j

theorem termsValid_append {a b : List (Term F)} (ha : TermsValid a) (hb : TermsValid b) :
    TermsValid (a ++ b) := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · exact ha t ht
  · exact hb t ht

theorem termsValid_scaleT (rho : F) {ts : List (Term F)} (h : TermsValid ts) :
    TermsValid (scaleT rho ts) := by
  intro t ht
  simp only [scaleT, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  exact h t' ht'

theorem scaleT_deg (rho : F) {ts : List (Term F)} {D : Nat} (h : ∀ t ∈ ts, ∀ i, termDeg t i ≤ D) :
    ∀ t ∈ scaleT rho ts, ∀ i, termDeg t i ≤ D := by
  intro t ht
  simp only [scaleT, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  exact h t' ht'

/-- The run of a masked sum-check on `u = rho :: r` ends with the unmasked claim equal to the
summand at `r` (the mask values true). -/
def MaskedGood (node : Nat → F) (D : Nat) (ts : List (Term F)) (gq : List (UniPoly F)) (sg : F)
    (Q : F → List F → List F) (u : List F) : Bool :=
  match scRunRust node (Q (u.getD 0 zero)) (fun _ => D) [] (mul (u.getD 0 zero) sg) (u.drop 1) with
  | some c => decide (sub c (mul (u.getD 0 zero) (maskVal gq 0 (u.drop 1))) = evalMle ts (u.drop 1))
  | none => false

/-- **The masked sum-check is sound.** If `Σ_cube F ≠ 0`, then for any mask message `S_G` and
any round strategy `Q rho`, at most `1 + N · D` of `|S|` of the challenges `(rho, r)` make the
run end with `reduced - rho Σ_i g_i(r_i) = F(r)`. -/
theorem masked_sumcheck_sound (S : List F) (hS : S.Nodup) (node : Nat → F) (h0 : node 0 = zero)
    (h1 : node 1 = one) (N D : Nat) (hdist : NodesDistinct node (D + 1))
    (ts : List (Term F)) (hvalid : TermsValid ts) (hD : ∀ t ∈ ts, ∀ i, termDeg t i ≤ D)
    (gq : List (UniPoly F)) (hgl : gq.length = N) (hgq : ∀ q ∈ gq, q.coeffs.length ≤ D + 1)
    (sg : F) (Q : F → List F → List F) (hF : cubeSum ts N ≠ zero) :
    ((tuples S (1 + N)).filter (MaskedGood node D ts gq sg Q)).length * S.length
      ≤ (1 + N * D) * S.length ^ (1 + N) := by
  let SG := cubeSum (maskTerms gq 0) N
  let A : List F → Bool := fun u => decide (mul (u.getD 0 zero) (sub sg SG) = cubeSum ts N)
  have hA : ((tuples S 1).filter A).length * S.length ≤ 1 * S.length ^ 1 := by
    rw [tuples_one_filter, Nat.pow_one]
    apply Nat.mul_le_mul_right
    have hroots := schwartzZippel_roots_le_deg 1 ⟨[neg (cubeSum ts N), sub sg SG]⟩ S hS
      (by simp) ⟨neg (cubeSum ts N), List.mem_cons_self .., fun h => hF (by
        rw [← neg_neg (cubeSum ts N), h, neg_zero F])⟩
    refine Nat.le_trans (Nat.le_of_eq ?_) hroots
    congr 1
    apply List.filter_congr
    intro rho _
    show decide (mul rho (sub sg SG) = cubeSum ts N)
      = decide (add (neg (cubeSum ts N)) (mul rho (add (sub sg SG) (mul rho zero))) = zero)
    rw [mul_zero, add_zero]
    apply decide_eq_decide.mpr
    constructor
    · intro h; rw [h, add_comm, add_right_neg]
    · intro h
      have := congrArg (fun z => add z (cubeSum ts N)) h
      simp only [zero_add] at this
      rw [← this, add_assoc, add_comm (mul rho _) (cubeSum ts N), ← add_assoc, add_comm (neg _),
        add_right_neg, zero_add]
  have hC := count_compose S 1 N 1 (N * D) A (MaskedGood node D ts gq sg Q) hA (fun p hp hAp => by
    obtain ⟨rho, τ, rfl, hτ⟩ := tuples_cons_of_mem S 0 p hp
    simp only [tuples, List.mem_singleton] at hτ
    subst hτ
    let ts' := ts ++ scaleT rho (maskTerms gq 0)
    have hfalse : mul rho sg ≠ cubeSum ts' N := by
      intro h
      rw [Wide.cubeSum_append, cubeSum_scaleT] at h
      have hA' : A [rho] = true := by
        apply decide_eq_true
        show mul rho (sub sg SG) = cubeSum ts N
        rw [mul_sub, h, sub_eq_add_neg, add_assoc, add_right_neg, add_zero]
      rw [hAp] at hA'
      cases hA'
    have hsc := sumcheck_sound_terms_rust S hS node h0 h1 N ts'
      (termsValid_append hvalid (termsValid_scaleT rho (maskTerms_valid gq 0))) (fun _ => D)
      (fun _ => hdist)
      (by
        intro t ht
        rcases List.mem_append.mp ht with ht | ht
        · exact hD t ht
        · exact scaleT_deg rho (maskTerms_deg D gq hgq 0) t ht)
      (Q rho) (mul rho sg) hfalse
    rw [degSum_const (fun _ => D) D N 0 (fun _ _ => rfl)] at hsc
    refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ ?_)) hsc
    intro rs hrs hgood
    have hrl : rs.length = N := tuples_length S N rs hrs
    unfold MaskedGood at hgood
    simp only [List.singleton_append, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
      at hgood
    apply decide_eq_true
    cases hrun : scRunRust node (Q rho) (fun _ => D) [] (mul rho sg) rs with
    | none => rw [hrun] at hgood; cases hgood
    | some c =>
      rw [hrun] at hgood
      have hc := of_decide_eq_true hgood
      show some c = some (evalMle ts' rs)
      congr 1
      rw [evalMle_append, evalMle_scaleT, evalMle_maskTerms rs gq 0 (by omega), ← hc,
        sub_add_cancel])
  exact hC

end Mask

end Dsig.Piop.ZkSound
