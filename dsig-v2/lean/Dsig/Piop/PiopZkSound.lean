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

## 2-5. The masked zerocheck of one table

The extracted witness: the blinded committed columns `Chat`, the Libra bank's cells `Gc`, the
`psi` limbs `Psi` (`ZkClaimsOk`). `libraEval_eq`: a slot's mask is a polynomial with at most
`2^ell` coefficients. `zk_zerocheck_sound`: a gate that is nonzero on a row of `Chat`'s slice
bounds the accepting runs of `zcZ` with claims holding by `(G - 1) + m + (1 + m d_zk)` of `|S|`
(`m = n + 2`); `zk_hbad_of_not_polyGateSat` gives its hypothesis from `Sat`'s gate clause.

Not yet: the inverse check, the channel check, their placement in the whole run, and
`piop_zk_sound` (the notes, "The hiding mode").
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

/-! ## 2. The Libra bank as polynomials

A slot of the committed mask bank is `2^4` cells per limb; its mask is
`g(Y) = Σ_l limb_l · mle(cells_l)(Y, Y^2, Y^4, …, Y^(2^(ell-1)), 0, …)` (`LimbMaskBank::eval`).
`mle_powerPoint` writes the extension at a power point as a polynomial with `2^ell`
coefficients (`polyOf`), so `g` has degree at most `2^ell - 1 = d_zk`, the bound the masked
sum-check needs. -/

section LibraPoly

variable {F : Type} [LawfulField F] [DecidableEq F]

/-- `[y, y^2, y^4, …]`, `ell` entries (`power_point` before its zero padding). -/
def powerPoint (y : F) : Nat → List F
  | 0 => []
  | ell + 1 => y :: powerPoint (mul y y) ell

/-- `c_0, 0, c_1, 0, …, c_k`: the coefficients of `c(Y^2)`. -/
def spread : List F → List F
  | [] => []
  | [c] => [c]
  | c :: c' :: cs => c :: zero :: spread (c' :: cs)

theorem evalCoeffs_spread (y : F) :
    ∀ cs : List F, UniPoly.evalCoeffs (spread cs) y = UniPoly.evalCoeffs cs (mul y y)
  | [] => rfl
  | [c] => by
    show add c (mul y zero) = add c (mul (mul y y) zero)
    rw [mul_zero, mul_zero]
  | c :: c' :: cs => by
    show add c (mul y (add zero (mul y (UniPoly.evalCoeffs (spread (c' :: cs)) y))))
      = add c (mul (mul y y) (UniPoly.evalCoeffs (c' :: cs) (mul y y)))
    rw [evalCoeffs_spread y (c' :: cs), zero_add, mul_assoc]

theorem spread_length : ∀ cs : List F, (spread cs).length + 1 ≤ 2 * cs.length ∨ cs = []
  | [] => Or.inr rfl
  | [_] => Or.inl (by simp [spread])
  | c :: c' :: cs => by
    rcases spread_length (c' :: cs) with h | h
    · left; simp only [spread, List.length_cons] at h ⊢; omega
    · cases h

def evenT (v : Nat → F) : Nat → F := fun j => v (2 * j)
def oddT (v : Nat → F) : Nat → F := fun j => v (2 * j + 1)

/-- The coefficients of `Y ↦ mle(v)(powerPoint Y ell)`. -/
def polyOf (v : Nat → F) : Nat → List F
  | 0 => [v 0]
  | ell + 1 =>
    UniPoly.addCoeffs (spread (polyOf (evenT v) ell))
      (zero :: spread (UniPoly.subCoeffs (polyOf (oddT v) ell) (polyOf (evenT v) ell)))

theorem polyOf_length : ∀ (ell : Nat) (v : Nat → F), (polyOf v ell).length ≤ 2 ^ ell
  | 0, _ => by simp [polyOf]
  | ell + 1, v => by
    have ha := polyOf_length ell (evenT v)
    have hb := polyOf_length ell (oddT v)
    have hs := UniPoly.subCoeffs_length_le (polyOf (oddT v) ell) (polyOf (evenT v) ell)
    refine Nat.le_trans (UniPoly.addCoeffs_length_le _ _) (Nat.max_le.mpr ⟨?_, ?_⟩)
    · rcases spread_length (polyOf (evenT v) ell) with h | h
      · rw [Nat.pow_succ]; omega
      · rw [h]; simp [spread]
    · simp only [List.length_cons]
      rcases spread_length (UniPoly.subCoeffs (polyOf (oddT v) ell) (polyOf (evenT v) ell)) with h | h
      · rw [Nat.pow_succ]; omega
      · rw [h]; simp only [spread, List.length_nil]; exact Nat.one_le_two_pow

/-- **The extension at a power point is a polynomial** with the coefficients `polyOf`. -/
theorem mle_powerPoint : ∀ (ell : Nat) (v : Nat → F) (y : F),
    mle v (powerPoint y ell) = UniPoly.evalCoeffs (polyOf v ell) y
  | 0, v, y => by
    show v 0 = add (v 0) (mul y zero)
    rw [mul_zero, add_zero]
  | ell + 1, v, y => by
    show mle (foldLow v y) (powerPoint (mul y y) ell) = _
    have hf : foldLow v y = fun j => add (evenT v j) (mul y (sub (oddT v j) (evenT v j))) := rfl
    rw [hf, mle_add, mle_scale, mle_sub, mle_powerPoint ell (evenT v), mle_powerPoint ell (oddT v),
      polyOf, UniPoly.evalCoeffs_add]
    show _ = add _ (add zero (mul y _))
    rw [evalCoeffs_spread, evalCoeffs_spread, UniPoly.evalCoeffs_sub, zero_add]

/-- Trailing zero coordinates read the table's low half. -/
theorem mle_append_zeros (v : Nat → F) (pt : List F) :
    ∀ k : Nat, mle v (pt ++ List.replicate k zero) = mle v pt
  | 0 => by simp
  | k + 1 => by
    rw [List.replicate_succ', ← List.append_assoc]
    show foldAll v ((pt ++ List.replicate k zero) ++ [zero]) 0 = _
    rw [foldAll_snoc, foldLow_zero]
    exact mle_append_zeros v pt k

/-- `LimbMaskBank::eval`: the mask of `slot` at `y`, cells `Gc slot l u` of limb `l`. -/
def libraEval (ι : Fp61 → F) (limb : Nat → F) (Gc : Nat → Nat → Nat → Fp61) (slot ell : Nat)
    (y : F) : F :=
  Dsig.Piop.ZkVerifier.sumF ((List.range 5).map (fun l =>
    mul (limb l) (mle (fun u => ι (Gc slot l u)) (powerPoint y ell ++ List.replicate (4 - ell) zero))))

/-- The coefficients of the mask of `slot`. -/
def libraPoly (ι : Fp61 → F) (limb : Nat → F) (Gc : Nat → Nat → Nat → Fp61) (slot ell : Nat) :
    UniPoly F :=
  ⟨((List.range 5).map (fun l => (polyOf (fun u => ι (Gc slot l u)) ell).map (mul (limb l)))).foldr
    UniPoly.addCoeffs []⟩

theorem foldr_addCoeffs_eval (y : F) : ∀ ps : List (List F),
    UniPoly.evalCoeffs (ps.foldr UniPoly.addCoeffs []) y
      = Dsig.Piop.ZkVerifier.sumF (ps.map (fun p => UniPoly.evalCoeffs p y))
  | [] => rfl
  | p :: ps => by
    show UniPoly.evalCoeffs (UniPoly.addCoeffs p (ps.foldr UniPoly.addCoeffs [])) y = add _ _
    rw [UniPoly.evalCoeffs_add, foldr_addCoeffs_eval y ps]
    rfl

theorem foldr_addCoeffs_length (B : Nat) : ∀ ps : List (List F), (∀ p ∈ ps, p.length ≤ B) →
    (ps.foldr UniPoly.addCoeffs []).length ≤ B
  | [], _ => Nat.zero_le _
  | p :: ps, h => Nat.le_trans (UniPoly.addCoeffs_length_le _ _)
      (Nat.max_le.mpr ⟨h p (List.mem_cons_self ..),
        foldr_addCoeffs_length B ps (fun q hq => h q (List.mem_cons_of_mem _ hq))⟩)

/-- **The mask of a slot is the polynomial `libraPoly`**, of at most `2^ell` coefficients. -/
theorem libraEval_eq (ι : Fp61 → F) (limb : Nat → F) (Gc : Nat → Nat → Nat → Fp61) (slot ell : Nat)
    (y : F) : libraEval ι limb Gc slot ell y = (libraPoly ι limb Gc slot ell).eval y := by
  unfold libraEval libraPoly UniPoly.eval
  rw [foldr_addCoeffs_eval, List.map_map]
  congr 1
  apply List.map_congr_left
  intro l _
  show _ = UniPoly.evalCoeffs ((polyOf _ ell).map (mul (limb l))) y
  rw [UniPoly.evalCoeffs_scale, mle_append_zeros, mle_powerPoint]

theorem libraPoly_length (ι : Fp61 → F) (limb : Nat → F) (Gc : Nat → Nat → Nat → Fp61)
    (slot ell : Nat) : (libraPoly ι limb Gc slot ell).coeffs.length ≤ 2 ^ ell := by
  apply foldr_addCoeffs_length
  intro p hp
  simp only [List.mem_map, List.mem_range] at hp
  obtain ⟨l, _, rfl⟩ := hp
  rw [List.length_map]
  exact polyOf_length ell _

end LibraPoly

/-! ## 3. Blinded columns and the claims on them

The extracted witness of the hiding mode: the blinded committed columns `Chat` (a table
assignment; `Chat t c (x + 2^n (z0 + 2 z1))` is `C^(x, z0, z1)`, and `Sat` reads only rows
`x < 2^n`, the `z = 0` slice), the Libra bank's cells `Gc slot limb cell`, and the limbs of the
blinded inverses `Psi term limb cell`. Public and preprocessed columns are zero off the slice
(`sliceExt`), which is what the verifier's `(1 - z0)(1 - z1) mle(·)` computes
(`mle_sliceExt`). -/

section Hat

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F)

/-- `f` on the `z = 0` slice of `n + 2` variables, zero on the three other copies. -/
def sliceExt (n : Nat) (f : Nat → F) : Nat → F := fun j => if j < 2 ^ n then f j else zero

theorem foldl_mul_scale (a : F) : ∀ (zs : List F),
    zs.foldl (fun acc z => mul acc (sub one z)) a =
      mul a (zs.foldl (fun acc z => mul acc (sub one z)) one)
  | [] => by simp [mul_one]
  | z :: zs => by
    simp only [List.foldl_cons, one_mul]
    rw [foldl_mul_scale (mul a (sub one z)) zs, foldl_mul_scale (sub one z) zs, mul_assoc]

theorem mle_tail_first (w : Nat → F) (hw : ∀ h, h ≠ 0 → w h = zero) :
    ∀ (zs : List F), mle w zs = mul (zs.foldl (fun acc z => mul acc (sub one z)) one) (w 0)
  | [] => by simp [mle, foldAll, one_mul]
  | z :: zs => by
    have hfold : ∀ h, h ≠ 0 → foldLow w z h = zero := fun h hh => by
      show add (w (2 * h)) (mul z (sub (w (2 * h + 1)) (w (2 * h)))) = zero
      rw [hw (2 * h) (by omega), hw (2 * h + 1) (by omega), sub_self, mul_zero, add_zero]
    have h0 : foldLow w z 0 = mul (sub one z) (w 0) := by
      show add (w 0) (mul z (sub (w 1) (w 0))) = _
      rw [hw 1 (by decide), zero_sub, mul_neg, sub_mul, one_mul, sub_eq_add_neg]
    show mle (foldLow w z) zs =
      mul (zs.foldl (fun acc x => mul acc (sub one x)) (mul one (sub one z))) (w 0)
    rw [mle_tail_first (foldLow w z) hfold zs, h0, one_mul, ← mul_assoc,
      foldl_mul_scale (sub one z) zs, mul_comm (sub one z)]

/-- `sliceMask` on a point `xs ++ [z0, z1]` with `|xs| = n`. -/
theorem sliceMask_split (n : Nat) (xs : List F) (z0 z1 : F) (hxs : xs.length = n) :
    sliceMask n (xs ++ [z0, z1]) = mul (sub one z0) (sub one z1) := by
  unfold sliceMask
  subst hxs
  simp [one_mul]

/-- **The verifier's value of a column that is zero off the slice** (for any blinded width `≥ n`). -/
theorem mle_sliceExt_gen (n : Nat) (f : Nat → F) (pt : List F) (hpt : n ≤ pt.length) :
    mle (sliceExt n f) pt = mul (sliceMask n pt) (mle f (pt.take n)) := by
  have hxs : (pt.take n).length = n := by simp [List.length_take]; omega
  conv => lhs; rw [← List.take_append_drop n pt]
  rw [mle_append, hxs]
  have hin : (fun hi => mle (fun lo => sliceExt n f (lo + 2 ^ n * hi)) (pt.take n))
      = fun hi => if hi = 0 then mle f (pt.take n) else zero := by
    funext hi
    by_cases h0 : hi = 0
    · rw [ite_eq_left h0]
      apply mle_congr
      intro x hx
      rw [hxs] at hx
      simp [sliceExt, h0, hx]
    · rw [ite_eq_right h0, ← mle_const zero (pt.take n)]
      apply mle_congr
      intro x _
      have : ¬ (x + 2 ^ n * hi < 2 ^ n) := by
        have : 2 ^ n ≤ 2 ^ n * hi := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero h0)
        omega
      simp [sliceExt, this]
  rw [hin, mle_tail_first _ (fun h hh => ite_eq_right hh)]
  rfl

/-- **The verifier's value of a column that is zero off the slice.** -/
theorem mle_sliceExt (n : Nat) (f : Nat → F) (xs : List F) (z0 z1 : F) (hxs : xs.length = n) :
    mle (sliceExt n f) (xs ++ [z0, z1]) = mul (mul (sub one z0) (sub one z1)) (mle f xs) := by
  have htake : (xs ++ [z0, z1]).take n = xs := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  rw [mle_sliceExt_gen n f (xs ++ [z0, z1]) (by simp; omega), sliceMask_split n xs z0 z1 hxs, htake]

/-- The slice indicator, `Π_{i ≥ n} (1 - z_i)` on the cube. -/
def sliceTab (n : Nat) : Nat → F := sliceExt n (fun _ => one)

theorem mle_sliceTab_gen (n : Nat) (pt : List F) (hpt : n ≤ pt.length) :
    mle (sliceTab n) pt = sliceMask n pt := by
  unfold sliceTab
  rw [mle_sliceExt_gen n _ pt hpt, mle_const, mul_one]

theorem mle_sliceTab (n : Nat) (xs : List F) (z0 z1 : F) (hxs : xs.length = n) :
    mle (sliceTab n) (xs ++ [z0, z1]) = mul (sub one z0) (sub one z1) := by
  unfold sliceTab
  rw [mle_sliceExt n _ xs z0 z1 hxs, mle_const, mul_one]

variable (limb : Nat → F) (d : CanonicalDescriptor) (pub Chat : TableAssignment)
  (Gc Psi : Nat → Nat → Nat → Fp61)

/-- The blinded table of column `c` of table `ti`: committed columns from `Chat` on all
`4 · 2^n` cells, the others on the slice only. -/
def hatTab (ti c : Nat) : Nat → F :=
  let t := d.tables.getD ti ⟨"", 0, []⟩
  match t.columns[c]? with
  | some (.committed nm) => fun j => ι (Chat t.name nm j)
  | some col => sliceExt t.logRows (fixedTable ι pub t col)
  | none => fun _ => zero

/-- Every claim holds on the extracted oracles: committed columns on `Chat`, Libra slots on
`Gc`, `psi` limbs on `Psi`. -/
def ZkClaimsOk (cls : ZClaims F) : Prop :=
  (∀ cl ∈ cls.cols, cl.value = mle (hatTab ι d pub Chat cl.table cl.column) cl.point) ∧
  (∀ cl ∈ cls.libra, cl.value = libraEval ι limb Gc cl.slot cl.ell cl.r) ∧
  (∀ cl ∈ cls.psi, cl.value = mle (fun j => ι (Psi cl.group cl.limb j)) cl.point)

instance (cls : ZClaims F) : Decidable (ZkClaimsOk ι limb d pub Chat Gc Psi cls) := by
  unfold ZkClaimsOk; exact inferInstance

end Hat

/-! ## 4. The interactive channel -/

section ZInteractive

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (P : List F → Nat → List F)

theorem zInteractive_recv (s : ISt F) (l : List UInt8) (n : Nat) :
    (zInteractive P).recv s l n = if (P s.pre s.k).length = n
      then .ok (P s.pre s.k, { s with k := s.k + 1 }) else .error .shape := rfl

theorem zInteractive_draw (pre : List F) (r : F) (rs : List F) (k : Nat) :
    (zInteractive P).draw ⟨pre, r :: rs, k⟩ = .ok (r, ⟨pre ++ [r], rs, k⟩) := rfl

theorem zInteractive_count (s : ISt F) (n : Nat) : (zInteractive P).count s n = .ok s := rfl

/-- **A masked sum-check's rounds on the interactive channel are `scRunRust`.** -/
theorem scZ_interactive (deg : Nat) (hd : 0 < deg) (pre0 rest : List F) (k0 : Nat) :
    ∀ (rs pref : List F) (c : F),
      scZ ι (zInteractive P) deg rs.length c pref ⟨pre0 ++ pref, rs ++ rest, k0 + pref.length⟩
        = match scRunRust (node ι) (fun q => P (pre0 ++ q) (k0 + q.length)) (fun _ => deg) pref c rs with
          | some c' => .ok ((pref ++ rs, c'), ⟨pre0 ++ pref ++ rs, rest, k0 + pref.length + rs.length⟩)
          | none => .error .shape
  | [], pref, c => by simp [scZ, scRunRust]
  | r :: rs, pref, c => by
    have ih := scZ_interactive deg hd pre0 rest k0 rs (pref ++ [r])
    simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
      List.singleton_append] at ih
    by_cases hlen : (P (pre0 ++ pref) (k0 + pref.length)).length = deg
    · have hsc : scRunRust (node ι) (fun q => P (pre0 ++ q) (k0 + q.length)) (fun _ => deg) pref c
          (r :: rs) = scRunRust (node ι) (fun q => P (pre0 ++ q) (k0 + q.length)) (fun _ => deg)
            (pref ++ [r]) (nodeNextRust (node ι) c (P (pre0 ++ pref) (k0 + pref.length)) r) rs := by
        simp only [scRunRust, hlen, hd, and_self, ite_true]
      rw [hsc]
      have e1 : k0 + (pref.length + 1) = k0 + pref.length + 1 := by omega
      rw [e1] at ih
      simp only [List.length_cons, scZ, zInteractive_recv, hlen, ite_true, bind, Except.bind,
        List.cons_append, zInteractive_draw]
      rw [show pre0 ++ pref ++ [r] = pre0 ++ (pref ++ [r]) by simp, ih]
      cases scRunRust (node ι) (fun q => P (pre0 ++ q) (k0 + q.length)) (fun _ => deg) (pref ++ [r])
          (nodeNextRust (node ι) c (P (pre0 ++ pref) (k0 + pref.length)) r) rs with
      | none => rfl
      | some c' =>
        simp only [List.append_assoc]
        congr 3
        omega
    · have hsc : scRunRust (node ι) (fun q => P (pre0 ++ q) (k0 + q.length)) (fun _ => deg) pref c
          (r :: rs) = none := by
        simp only [scRunRust, hlen, false_and, ite_false]
      rw [hsc]
      simp only [List.length_cons, scZ, zInteractive_recv, hlen, ite_false, bind, Except.bind]

theorem drawN_zInteractive (rest : List F) :
    ∀ (tau pre : List F) (k : Nat),
      drawN (zInteractive P) tau.length ⟨pre, tau ++ rest, k⟩ = .ok (tau, ⟨pre ++ tau, rest, k⟩)
  | [], pre, k => by simp [drawN]
  | r :: tau, pre, k => by
    simp only [List.length_cons, drawN, List.cons_append, zInteractive_draw, bind, Except.bind]
    rw [drawN_zInteractive rest tau (pre ++ [r]) k]
    simp

end ZInteractive

/-! ## 5. One table's masked zerocheck

`zcZ` of table `ti` (`n` rows bits, `m = n + 2` rounds over `(x, z0, z1)`) runs, after
`gamma` and `tau`, the masked sum-check of `eq(tau, ·) · slice · Σ_j gamma^j gate_j(C^)`
(`zkTerms`). Its true sum is the extension at `tau` of `slice · Σ_j gamma^j gate_j(C^)`, which
is `Σ_j gamma^j gate_j(C)` on the slice and zero elsewhere, so a gate that fails on a row of
`C` makes it nonzero for all but `(G - 1) + m` of the `(gamma, tau)`; off those,
`masked_sumcheck_sound` applies with degree `d_zk`. -/

section ZkZerocheck

variable {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) (limb : Nat → F)
  (d : CanonicalDescriptor) (pub Chat : TableAssignment) (Gc Psi : Nat → Nat → Nat → Fp61)
  (P : List F → Nat → List F) (ti : Nat)

theorem dzkOf_spec (r : Nat) : r ≤ dzkOf r ∧ dzkOf r + 1 = 2 ^ ellOf r := by
  obtain ⟨k, hk⟩ := Nat.isPowerOfTwo_nextPowerOfTwo (r + 1)
  have hle := Nat.le_nextPowerOfTwo (r + 1)
  unfold dzkOf ellOf
  rw [hk, Nat.log2_two_pow]
  rw [hk] at hle
  have := @Nat.one_le_two_pow k
  omega

abbrev zkTable : EmitTable := d.tables.getD ti ⟨"", 0, []⟩
abbrev zkRaw : Nat := ((gatesOf d ti).map (fun g => exprDegree g.expr)).foldr max 0 + 2
abbrev zkHat : String → Nat → F := fun nm => hatTab ι d pub Chat ti (colIdx (zkTable d ti) nm)

/-- The summand of the masked zerocheck, `slice · eq(tau, ·) · Σ_j gamma^j gate_j(C^)`. -/
def zkTerms (tau : List F) (gp : List F) : List (Term F) :=
  prependF (Factor.full (sliceTab (zkTable d ti).logRows))
    (zcTerms ι (eqTab tau) (zkHat ι d pub Chat ti) (gatesOf d ti) gp)

/-- The batched gate table on the slice, zero off it. -/
def zkGTab (gp : List F) : Nat → F :=
  fun x => mul (sliceTab (zkTable d ti).logRows x) (gTab ι (zkHat ι d pub Chat ti) (gatesOf d ti) gp x)

theorem evalTerms_prependF (f : Factor F) (x : Nat) :
    ∀ ts : List (Term F), evalTerms (prependF f ts) x = mul (f.tab x) (evalTerms ts x)
  | [] => (mul_zero _).symm
  | t :: ts => by
    show add (mul t.1 (mul (f.tab x) (prodAt t.2 x))) (evalTerms (prependF f ts) x)
      = mul (f.tab x) (add (mul t.1 (prodAt t.2 x)) (evalTerms ts x))
    rw [evalTerms_prependF f x ts, left_distrib, ← mul_assoc, ← mul_assoc, mul_comm t.1 (f.tab x)]

theorem cubeSum_zkTerms (tau gp : List F) :
    cubeSum (zkTerms ι d pub Chat ti tau gp) tau.length = mle (zkGTab ι d pub Chat ti gp) tau := by
  rw [← sum_eq_mul_eq_mle]
  unfold cubeSum
  apply sumTo_congr
  intro x _
  unfold zkTerms zkGTab
  rw [evalTerms_prependF, evalTerms_eq, evalTermsV_zcTerms]
  show mul (sliceTab _ x) (mul (eqTab tau x) _) = mul (eqTab tau x) (mul (sliceTab _ x) _)
  rw [← mul_assoc, ← mul_assoc, mul_comm (sliceTab _ x)]
  rfl

theorem zkTerms_valid (tau gp : List F) : TermsValid (zkTerms ι d pub Chat ti tau gp) := by
  intro t ht f hf
  simp only [zkTerms, prependF, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  rcases List.mem_cons.mp hf with rfl | hf
  · exact Factor.full_valid _
  · exact zcTerms_valid ι _ _ _ _ t' ht' f hf

theorem zkTerms_deg (tau gp : List F) :
    ∀ t ∈ zkTerms ι d pub Chat ti tau gp, ∀ i, termDeg t i ≤ zkRaw d ti := by
  intro t ht i
  simp only [zkTerms, prependF, List.mem_map] at ht
  obtain ⟨t', ht', rfl⟩ := ht
  have h := zcTerms_deg ι _ _ _ _ (zkRaw d ti - 1) (fun g hg => by
    have := le_foldr_max (fun g : EmitPolyGate => exprDegree g.expr) _ g hg
    simp only [zkRaw]; omega) t' ht' i
  show ((Factor.full (sliceTab (zkTable d ti).logRows) :: t'.2).filter (fun f => f.dep i)).length
    ≤ zkRaw d ti
  rw [List.filter_cons_of_pos (by rfl), List.length_cons]
  unfold termDeg at h
  have hz : 2 ≤ zkRaw d ti := Nat.le_add_left 2 _
  omega

/-- The masks of slots `slot0 .. slot0 + m - 1` as polynomials. -/
def zkMasks (slot0 m ell : Nat) : List (UniPoly F) :=
  (List.range m).map (fun i => libraPoly ι limb Gc (slot0 + i) ell)

theorem maskVal_range' (f : Nat → UniPoly F) (rs : List F) :
    ∀ (k j : Nat), maskVal ((List.range' j k).map f) j rs
      = Dsig.Piop.ZkVerifier.sumF ((List.range' j k).map (fun i => (f i).eval (rs.getD i zero)))
  | 0, _ => rfl
  | k + 1, j => by
    show add _ (maskVal ((List.range' (j + 1) k).map f) (j + 1) rs) = add _ _
    rw [maskVal_range' f rs k (j + 1)]
    rfl

theorem zipIdx_zip_map {α : Type} (rs ge : List F) (h : rs.length = ge.length) (f : F → F → Nat → α) :
    (rs.zip ge).zipIdx.map (fun ((r, g), i) => f r g i)
      = (List.range rs.length).map (fun i => f (rs.getD i zero) (ge.getD i zero) i) := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_zip, List.getElem_range]
    have hi : i < rs.length := by simp at h2; exact h2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp only [Option.getD_some, Nat.zero_add]

theorem readZ_true (refs : List Nat) (pt : List F)
    (hpt : (zkTable d ti).logRows ≤ pt.length) (label : List UInt8) (s s' : ISt F)
    (value : Nat → F) (cls : List (ColClaim F))
    (h : readZ ι (zInteractive P) d pub ti refs pt label s = .ok ((value, cls), s'))
    (hcl : ∀ cl ∈ cls, cl.value = mle (hatTab ι d pub Chat cl.table cl.column) cl.point) (c : Nat)
    (hc : c ∈ refs ∨ (zkTable d ti).columns.length ≤ c) :
    value c = mle (hatTab ι d pub Chat ti c) pt ∧ s' = ⟨s.pre, s.rest, s.k + 1⟩ := by
  unfold readZ at h
  simp only [zInteractive_recv] at h
  by_cases hl : (P s.pre s.k).length
      = (refs.filter (fun c => isSent (d.tables.getD ti ⟨"", 0, []⟩) [] ti c)).length
  · simp only [hl, ite_true, bind, Except.bind, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨hv, hcls⟩, hs'⟩ := h
    refine ⟨?_, hs'.symm⟩
    subst hv
    dsimp only
    unfold hatTab
    unfold zkTable at hpt hc
    generalize ht : d.tables.getD ti ⟨"", 0, []⟩ = t at *
    by_cases hsent : isSent t [] ti c = true
    · rw [ite_eq_left hsent]
      have hin : c ∈ refs := by
        rcases hc with hc | hc
        · exact hc
        · exfalso
          have : t.columns[c]? = none := List.getElem?_eq_none hc
          simp [isSent, this] at hsent
      have hmem : (⟨ti, c, pt, (P s.pre s.k).getD
          ((refs.filter (fun c => isSent t [] ti c)).idxOf c) zero⟩ : ColClaim F) ∈ cls := by
        rw [← hcls]
        exact List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hin, hsent⟩, rfl⟩
      have := hcl _ hmem
      unfold hatTab at this
      rw [ht] at this
      exact this
    · rw [ite_eq_right hsent]
      cases hcol : t.columns[c]? with
      | none =>
        simp only [List.getD_eq_getElem?_getD, hcol, Option.getD_none]
        show mul _ (mle (fun _ => zero) (pt.take t.logRows)) = mle (fun _ => zero) _
        rw [mle_const, mle_const, mul_zero]
      | some col =>
        simp only [List.getD_eq_getElem?_getD, hcol, Option.getD_some]
        cases col with
        | committed nm => simp [isSent, hcol] at hsent
        | pubCol nm => exact (mle_sliceExt_gen t.logRows _ pt hpt).symm
        | preprocessedIndex nm => exact (mle_sliceExt_gen t.logRows _ pt hpt).symm
        | preprocessedValues nm vs => exact (mle_sliceExt_gen t.logRows _ pt hpt).symm
  · simp only [hl, ite_false, bind, Except.bind] at h
    cases h

/-- The masked zerocheck of table `ti` from challenges `pre0`, message count `k0` and Libra slot
`slot0`, on the challenges `u ++ more`, accepts and its claims hold. -/
def ZcZGood (slot0 : Nat) (pre0 : List F) (k0 : Nat) (more : List F) (u : List F) : Bool :=
  match zcZ ι (zInteractive P) d pub ti slot0 ⟨pre0, u ++ more, k0⟩ with
  | .ok (cls, _) => decide (ZkClaimsOk ι limb d pub Chat Gc Psi cls)
  | .error _ => false

theorem split_two (rs : List F) (n : Nat) (h : rs.length = n + 2) :
    ∃ xs z0 z1, rs = xs ++ [z0, z1] ∧ xs.length = n := by
  refine ⟨rs.take n, rs[n]'(by omega), rs[n + 1]'(by omega), ?_, by simp; omega⟩
  conv => lhs; rw [← List.take_append_drop n rs]
  congr 1
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_cons, List.length_nil] at h2
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp [List.getElem_drop]

theorem list_eq_range_getD (l : List F) : l = (List.range l.length).map (fun i => l.getD i zero) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1]

theorem logRows_le_rOf (d : CanonicalDescriptor) (ti : Nat) :
    (zkTable d ti).logRows ≤ rOf d ti := by
  unfold rOf rowVars zkTable; omega

theorem logRows_le_mOf (d : CanonicalDescriptor) (ti : Nat) :
    (zkTable d ti).logRows ≤ mOf d ti := by
  unfold mOf rOf rowVars zkTable; omega

/-- **A good masked zerocheck run is a good masked sum-check run** of `zkTerms` with the masks
of its slots, the mask message sent after `tau` and the rounds after `rho`. -/
theorem zcZGood_masked (slot0 : Nat) (pre0 : List F) (k0 : Nat) (more : List F) (g : F)
    (tau : List F) (rho : F) (rs : List F) (htau : tau.length = mOf d ti)
    (hrs : rs.length = mOf d ti)
    (h : ZcZGood ι limb d pub Chat Gc Psi P ti slot0 pre0 k0 more (g :: (tau ++ rho :: rs)) = true) :
    MaskedGood (node ι) (dzkOf (zkRaw d ti))
      (zkTerms ι d pub Chat ti tau (powers g (gatesOf d ti).length))
      (zkMasks ι limb Gc slot0 (mOf d ti) (ellOf (zkRaw d ti)))
      ((P (pre0 ++ [g] ++ tau) k0).getD 0 zero)
      (fun rho q => P (pre0 ++ [g] ++ tau ++ [rho] ++ q) (k0 + 1 + q.length)) (rho :: rs) = true := by
  have hD : 0 < dzkOf (zkRaw d ti) := by
    have := (dzkOf_spec (zkRaw d ti)).1
    have : 2 ≤ zkRaw d ti := Nat.le_add_left 2 _
    omega
  unfold ZcZGood zcZ at h
  simp only [List.cons_append, List.append_assoc, zInteractive_draw, bind, Except.bind] at h
  rw [← htau, drawN_zInteractive] at h
  simp only at h
  unfold maskedSc at h
  simp only [zInteractive_count, zInteractive_recv, bind, Except.bind] at h
  by_cases h1 : (P (pre0 ++ [g] ++ tau) k0).length = 1
  · rw [ite_eq_left h1] at h
    simp only [zInteractive_draw] at h
    have hsc := scZ_interactive ι P _ hD (pre0 ++ [g] ++ tau ++ [rho]) more (k0 + 1) rs []
      (mul rho ((P (pre0 ++ [g] ++ tau) k0).getD 0 zero))
    simp only [List.append_nil, List.length_nil, Nat.add_zero] at hsc
    rw [htau, ← hrs, hsc] at h
    unfold MaskedGood
    simp only [List.getD_cons_zero, List.drop_succ_cons, List.drop_zero]
    cases hrun : scRunRust (node ι) (fun q => P (pre0 ++ [g] ++ tau ++ [rho] ++ q) (k0 + 1 + q.length))
        (fun _ => dzkOf (zkRaw d ti)) [] (mul rho ((P (pre0 ++ [g] ++ tau) k0).getD 0 zero)) rs with
    | none =>
      rw [hrun] at h
      simp at h
    | some c =>
      rw [hrun] at h
      simp only at h
      by_cases h2 : (P (pre0 ++ [g] ++ tau ++ [rho] ++ rs) (k0 + 1 + rs.length)).length = rs.length
      · rw [ite_eq_left h2] at h
        simp only [List.nil_append] at h
        generalize hre : readZ ι (zInteractive P) d pub ti _ rs labelZcEvals _ = re at h
        rcases re with e | ⟨⟨value, cls⟩, s'⟩
        · simp at h
        · simp only at h
          generalize hge : P (pre0 ++ [g] ++ tau ++ [rho] ++ rs) (k0 + 1 + rs.length) = ge at h h2
          by_cases hchk : sub c (mul rho (Dsig.Piop.ZkVerifier.sumF ge)) =
              mul (mul (eqPt tau rs) (sliceMask (zkTable d ti).logRows rs))
                (gateComb ι (gatesOf d ti) (powers g (gatesOf d ti).length) (envOf (zkTable d ti) value))
          · rw [ite_eq_left hchk] at h
            have hcl : ZkClaimsOk ι limb d pub Chat Gc Psi _ := of_decide_eq_true h
            apply decide_eq_true
            -- the mask values are the masks at the round challenges
            have hmask : maskVal (zkMasks ι limb Gc slot0 (mOf d ti)
                (ellOf (zkRaw d ti))) 0 rs = Dsig.Piop.ZkVerifier.sumF ge := by
              unfold zkMasks
              rw [List.range_eq_range', maskVal_range', list_eq_range_getD ge, h2, hrs,
                ← List.range_eq_range']
              congr 1
              apply List.map_congr_left
              intro i hi
              rw [List.mem_range] at hi
              have hmem := hcl.2.1 ⟨slot0 + i, ellOf (zkRaw d ti), rs.getD i zero, ge.getD i zero⟩ (by
                show _ ∈ List.map _ _
                rw [zipIdx_zip_map rs ge h2.symm (fun r g i =>
                  (⟨slot0 + i, ellOf (zkRaw d ti), r, g⟩ : LibraClaim F))]
                exact List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩)
              have hmem' : ge.getD i zero
                  = libraEval ι limb Gc (slot0 + i) (ellOf (zkRaw d ti)) (rs.getD i zero) := hmem
              rw [hmem', libraEval_eq]
            have hle : (zkTable d ti).logRows ≤ rs.length := by rw [hrs]; exact logRows_le_mOf d ti
            rw [hmask, hchk]
            unfold zkTerms
            rw [evalMle_prependF, evalMle_zcTerms ι tau _ (by rw [htau, hrs])]
            show _ = mul (mle (sliceTab (zkTable d ti).logRows) rs) _
            rw [mle_sliceTab_gen _ rs hle, eqPt_eq,
              mul_comm (eqPoints tau rs) (sliceMask (zkTable d ti).logRows rs), mul_assoc]
            congr 2
            apply gateComb_congr
            intro gt hgt nm hnm
            show value (colIdx _ nm) = _
            apply (readZ_true ι d pub Chat P ti _ rs hle _ _ _ value cls hre hcl.1 _ _).1
            by_cases hlt : colIdx (zkTable d ti) nm < (zkTable d ti).columns.length
            · left
              simp only [refsOf, List.mem_filter, List.mem_range, hlt, true_and, List.contains_iff_mem,
                List.mem_map]
              exact ⟨nm, List.mem_flatMap.mpr ⟨gt, hgt, hnm⟩, rfl⟩
            · right; omega
          · rw [ite_eq_right hchk] at h
            simp at h
      · rw [ite_eq_right h2] at h
        simp at h
  · rw [ite_eq_right h1] at h
    simp at h

/-- **Masked zerocheck soundness.** If some gate of table `ti` is nonzero on some row of the
committed columns' slice (`C = C^(·, 0, …, 0)`), then for any prover, prefix and Libra slot, the
`1 + m + 1 + m` challenges `(gamma, tau, rho, rounds)` of the masked zerocheck (`m = mOf d ti`) on
which it accepts with every claim holding on `Chat` and `Gc` number at most
`(G - 1) + m + (1 + m · d_zk)` of `|S|`. -/
theorem zk_zerocheck_sound (hι : NodeEmb ι) (S : List F) (hS : S.Nodup) (slot0 : Nat)
    (pre0 : List F) (k0 : Nat) (more : List F) (hdeg : dzkOf (zkRaw d ti) + 1 ≤ p61)
    (hbad : ∃ g ∈ gatesOf d ti, ∃ x, x < 2 ^ (zkTable d ti).logRows ∧
      evalF ι (fun nm => zkHat ι d pub Chat ti nm x) g.expr ≠ zero) :
    ((tuples S (1 + mOf d ti + (1 + mOf d ti))).filter
        (ZcZGood ι limb d pub Chat Gc Psi P ti slot0 pre0 k0 more)).length * S.length
      ≤ ((gatesOf d ti).length - 1 + mOf d ti
          + (1 + mOf d ti * dzkOf (zkRaw d ti)))
        * S.length ^ (1 + mOf d ti + (1 + mOf d ti)) := by
  obtain ⟨g0, hg0, x0, hx0, hne⟩ := hbad
  have hm : ∀ x, x < 2 ^ (zkTable d ti).logRows → sliceTab (F := F) (zkTable d ti).logRows x = one :=
    fun x hx => by
      show (if x < 2 ^ (zkTable d ti).logRows then (one : F) else zero) = one
      rw [ite_eq_left hx]
  have hslice := hm x0 hx0
  have hle : (zkTable d ti).logRows ≤ mOf d ti := logRows_le_mOf d ti
  generalize hn : mOf d ti = m at hle ⊢
  have hx0m : x0 < 2 ^ m := by
    have : 2 ^ (zkTable d ti).logRows ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hle
    omega
  let tab := zkHat ι d pub Chat ti
  let gs := gatesOf d ti
  let G := gs.length
  let gp : F → List F := fun γ => powers γ G
  let cs : List F := gs.map (fun g => evalF ι (fun nm => tab nm x0) g.expr)
  let D := dzkOf (zkRaw d ti)
  -- gamma
  let A1 : List F → Bool := fun u =>
    decide (zkGTab ι d pub Chat ti (gp (u.getD 0 zero)) x0 = zero)
  have hA1 : ((tuples S 1).filter A1).length * S.length ≤ (G - 1) * S.length ^ 1 := by
    rw [tuples_one_filter, Nat.pow_one]
    apply Nat.mul_le_mul_right
    have hG : 1 ≤ G := List.length_pos_of_mem hg0
    have hroots := schwartzZippel_roots_le_deg (G - 1) ⟨cs⟩ S hS
      (by show cs.length ≤ G - 1 + 1; simp only [cs, List.length_map]; omega)
      ⟨_, List.mem_map.mpr ⟨g0, hg0, rfl⟩, hne⟩
    refine Nat.le_trans (Nat.le_of_eq ?_) hroots
    congr 1
    apply List.filter_congr
    intro γ _
    show decide (mul (sliceTab _ x0) (gateComb ι gs (powers γ gs.length) (fun nm => tab nm x0)) = zero) = _
    rw [hslice, one_mul, gateComb_powers]
    rfl
  -- tau
  let B : List F → Bool := fun u =>
    A1 (u.take 1) || decide (mle (zkGTab ι d pub Chat ti (gp (u.getD 0 zero))) (u.drop 1) = zero)
  have hB := count_compose S 1 m (G - 1) m A1 B hA1 (fun p hp hAp => by
    obtain ⟨γ, τ, rfl, hτ⟩ := tuples_cons_of_mem S 0 p hp
    simp only [tuples, List.mem_singleton] at hτ
    subst hτ
    have hcongr : (tuples S m).filter (fun s => B ([γ] ++ s))
        = (tuples S m).filter (fun s => decide (mle (zkGTab ι d pub Chat ti (gp γ)) s = zero)) := by
      apply List.filter_congr
      intro s _
      show (A1 [γ] || _) = _
      rw [hAp]
      simp
    rw [hcongr]
    apply mle_zero_count S hS _ m
    refine ⟨x0, hx0m, fun h0 => ?_⟩
    have : A1 [γ] = true := decide_eq_true h0
    rw [hAp] at this
    cases this)
  -- the masked sum-check
  have hC := count_compose S (1 + m) (1 + m) (G - 1 + m) (1 + m * D) B
    (ZcZGood ι limb d pub Chat Gc Psi P ti slot0 pre0 k0 more) hB (fun p hp hBp => by
      obtain ⟨γ, τ, rfl, hτ⟩ := tuples_cons_of_mem S m p (by rwa [Nat.add_comm] at hp)
      have hτl : τ.length = m := tuples_length S m τ hτ
      have hmz : mle (zkGTab ι d pub Chat ti (gp γ)) τ ≠ zero := by
        intro h0
        have : B (γ :: τ) = true := by
          show (A1 [γ] || _) = true
          simp only [List.getD_cons_zero, List.drop_succ_cons, List.drop_zero, h0, decide_true,
            Bool.or_true]
        rw [hBp] at this
        cases this
      have hF : cubeSum (zkTerms ι d pub Chat ti τ (gp γ)) m ≠ zero := by
        rw [← hτl, cubeSum_zkTerms]
        exact hmz
      have hspec := dzkOf_spec (zkRaw d ti)
      have hsc := masked_sumcheck_sound S hS (node ι) hι.map_zero hι.map_one m D
        (nodesDistinct_of_emb ι hι _ hdeg) (zkTerms ι d pub Chat ti τ (gp γ))
        (zkTerms_valid ι d pub Chat ti τ (gp γ))
        (fun t ht i => Nat.le_trans (zkTerms_deg ι d pub Chat ti τ (gp γ) t ht i) hspec.1)
        (zkMasks ι limb Gc slot0 m (ellOf (zkRaw d ti))) (by simp [zkMasks])
        (fun q hq => by
          simp only [zkMasks, List.mem_map] at hq
          obtain ⟨i, _, rfl⟩ := hq
          have := libraPoly_length ι limb Gc (slot0 + i) (ellOf (zkRaw d ti))
          omega)
        ((P (pre0 ++ [γ] ++ τ) k0).getD 0 zero)
        (fun rho q => P (pre0 ++ [γ] ++ τ ++ [rho] ++ q) (k0 + 1 + q.length)) hF
      refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ ?_)) hsc
      intro u hu hgood
      obtain ⟨rho, rs, rfl, hrs⟩ := tuples_cons_of_mem S m u (by rwa [Nat.add_comm] at hu)
      have hrl : rs.length = m := tuples_length S m rs hrs
      have := zcZGood_masked ι limb d pub Chat Gc Psi P ti slot0 pre0 k0 more γ τ rho rs
        (by rw [hτl, hn]) (by rw [hrl, hn]) (by rw [List.cons_append] at hgood; exact hgood)
      rw [hn] at this
      exact this)
  exact hC

/-- On the slice, the blinded tables are the true columns `Sat` reads. -/
theorem zkHat_eq_colTab (nm : String) (x : Nat) (hx : x < 2 ^ (zkTable d ti).logRows) :
    zkHat ι d pub Chat ti nm x = colTab ι d pub Chat [] ti (colIdx (zkTable d ti) nm) x := by
  unfold zkHat hatTab colTab
  unfold zkTable at hx ⊢
  generalize d.tables.getD ti ⟨"", 0, []⟩ = t at *
  generalize colIdx t nm = c
  cases hc : t.columns[c]? with
  | none => rfl
  | some col =>
    cases col with
    | committed _ => rfl
    | pubCol _ => simp [sliceExt, hx, fixedTable]
    | preprocessedIndex _ => simp [sliceExt, hx]
    | preprocessedValues _ _ => simp [sliceExt, hx]

/-- **A gate `Sat` rejects on `Chat` is a gate the masked zerocheck sees fail**: the hypothesis
of `zk_zerocheck_sound`. -/
theorem zk_hbad_of_not_polyGateSat (hι : FpHom ι) (g : EmitPolyGate) (hg : g ∈ d.polyGates)
    (ht : (findTable d g.table).isSome) (hsat : polyGateSat d pub Chat g = false) :
    ∃ g' ∈ gatesOf d (tableIdx d g.table), ∃ x, x < 2 ^ (zkTable d (tableIdx d g.table)).logRows ∧
      evalF ι (fun nm => zkHat ι d pub Chat (tableIdx d g.table) nm x) g'.expr ≠ zero := by
  obtain ⟨g', hg', x, hx, hne⟩ := zerocheck_hbad_of_not_polyGateSat ι hι d pub Chat g hg ht hsat
  refine ⟨g', hg', x, hx, ?_⟩
  rwa [evalF_congr ι _ _ g'.expr (fun nm _ => zkHat_eq_colTab ι d pub Chat _ nm x hx)]

end ZkZerocheck

end Dsig.Piop.ZkSound
