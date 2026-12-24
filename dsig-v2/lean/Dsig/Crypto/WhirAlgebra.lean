-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Crypto.WhirProtocol
import Dsig.Tactics.FieldAlg
import Dsig.Tactics.StdAxioms

/-!
# `Dsig.Crypto.WhirAlgebra` — coefficient lists under folding, and the weighted sum of a round

Facts about the polynomial side of `Dsig.Crypto.WhirProtocol`, over any commutative ring:

* `evalCoeffs_foldC`, `mleC_powPoint`: binding variable `0` at `x` and squaring the point leaves the
  univariate value, so the multilinear value at `(y, y^2, y^4, …)` is the univariate value at `y`.
* `lin a z b` is `a + z b` on coefficient lists of one length; `foldC`, `foldCs`, `mleC`,
  `evalCoeffs` and `wsum` are linear in the polynomial (`*_lin`).
* `wsum_round`: the weighted sum after binding one more variable at `X` is a polynomial of degree
  at most two in `X`, and its values at `0` and `1` add up to the weighted sum before: the round
  polynomial of the sum-check, for any polynomial `U`.
* `quadStep_eval`, `quad_sum`: the verifier's step is the value at the challenge of the quadratic
  it reads off the message `(c0, c2)` and the claim, whose values at `0` and `1` add up to the
  claim.
* `wsum_append`, `wsum_mkTerms`, `combine_eq`: the weighted sum of new terms at whole points is
  the combination of the polynomial's values there, a polynomial in the combining challenge.
-/

namespace Dsig.Crypto.Whir

open Dsig.Piop CommRingOps LawfulCommRing UniPoly

set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {F : Type} [LawfulCommRing F]

/-! ## Folding coefficient lists -/

theorem foldCs_append (rs ss c : List F) : foldCs (rs ++ ss) c = foldCs ss (foldCs rs c) := by
  induction rs generalizing c with
  | nil => rfl
  | cons r rs ih => exact ih (foldC r c)

theorem foldCs_snoc (rs : List F) (r : F) (c : List F) : foldCs (rs ++ [r]) c = foldC r (foldCs rs c) := by
  rw [foldCs_append]; rfl

theorem foldC_length (r : F) (c : List F) : (foldC r c).length = (c.length + 1) / 2 := by
  match c with
  | [] => simp [foldC]
  | [_] => simp [foldC]
  | _ :: _ :: rest =>
    have ih := foldC_length r rest
    simp only [foldC, List.length_cons, ih]; omega

/-- `rs.length` folds of `D 2^(rs.length)` coefficients leave `D`. -/
theorem foldCs_length (rs c : List F) (D : Nat) (h : c.length = D * 2 ^ rs.length) :
    (foldCs rs c).length = D := by
  induction rs generalizing c with
  | nil => simpa [foldCs] using h
  | cons r rs ih =>
    apply ih
    rw [foldC_length, h, List.length_cons, Nat.pow_succ]
    generalize 2 ^ rs.length = x
    rw [← Nat.mul_assoc]; omega

theorem foldCs_length_le (rs c : List F) (n : Nat) (h : c.length ≤ 2 ^ (rs.length + n)) :
    (foldCs rs c).length ≤ 2 ^ n := by
  induction rs generalizing c with
  | nil => simpa [foldCs] using h
  | cons r rs ih =>
    apply ih
    rw [foldC_length]
    rw [List.length_cons, Nat.add_right_comm, Nat.pow_succ] at h
    omega

theorem foldCs_length_eq (rs a b : List F) (h : a.length = b.length) :
    (foldCs rs a).length = (foldCs rs b).length := by
  induction rs generalizing a b with
  | nil => exact h
  | cons r rs ih => exact ih _ _ (by rw [foldC_length, foldC_length, h])

/-- `c(x) = c_even(x^2) + x c_odd(x^2)`. -/
theorem evalCoeffs_foldC (c : List F) (x : F) : evalCoeffs (foldC x c) (mul x x) = evalCoeffs c x := by
  match c with
  | [] => rfl
  | [a] => simp only [foldC, evalCoeffs, mul_zero]
  | a :: b :: rest =>
    have ih := evalCoeffs_foldC rest x
    simp only [foldC, evalCoeffs, ih]
    field_alg

theorem mleC_cons (c : List F) (p : F) (ps : List F) : mleC c (p :: ps) = mleC (foldC p c) ps := rfl

/-- The multilinear value at `(y, y^2, y^4, …)` is the univariate value at `y`. -/
theorem mleC_powPoint (c : List F) (y : F) (n : Nat) (h : c.length ≤ 2 ^ n) :
    mleC c (powPoint y n) = evalCoeffs c y := by
  induction n generalizing c y with
  | zero =>
    match c, h with
    | [], _ => rfl
    | [a], _ => simp only [mleC, powPoint, foldCs, List.headD_cons, evalCoeffs, mul_zero, add_zero]
    | _ :: _ :: _, h => simp at h
  | succ n ih =>
    rw [powPoint, mleC_cons, ih _ _ (by rw [foldC_length, Nat.pow_succ] at *; omega), evalCoeffs_foldC]

theorem length_powPoint (y : F) (n : Nat) : (powPoint y n).length = n := by
  induction n generalizing y with
  | zero => rfl
  | succ n ih => simp only [powPoint, List.length_cons, ih]

/-! ## Linearity in the polynomial -/

/-- `a + z b`, for coefficient lists of one length. -/
def lin (a : List F) (z : F) (b : List F) : List F := List.zipWith (fun x y => add x (mul z y)) a b

theorem length_lin (a : List F) (z : F) (b : List F) (h : a.length = b.length) :
    (lin a z b).length = a.length := by
  simp [lin, List.length_zipWith, h]

theorem foldC_lin (r z : F) (a b : List F) (h : a.length = b.length) :
    foldC r (lin a z b) = lin (foldC r a) z (foldC r b) := by
  match a, b, h with
  | [], [], _ => rfl
  | [_], [_], _ => rfl
  | x1 :: x2 :: a, y1 :: y2 :: b, h =>
    have ih := foldC_lin r z a b (by simpa using h)
    simp only [lin, List.zipWith_cons_cons, foldC] at ih ⊢
    rw [ih]
    congr 1
    field_alg
  | [_], _ :: _ :: _, h => simp at h
  | _ :: _ :: _, [_], h => simp at h

theorem foldCs_lin (rs : List F) (z : F) (a b : List F) (h : a.length = b.length) :
    foldCs rs (lin a z b) = lin (foldCs rs a) z (foldCs rs b) := by
  induction rs generalizing a b with
  | nil => rfl
  | cons r rs ih =>
    simp only [foldCs]
    rw [foldC_lin r z a b h, ih _ _ (by rw [foldC_length, foldC_length, h])]

theorem evalCoeffs_lin (a b : List F) (z x : F) (h : a.length = b.length) :
    evalCoeffs (lin a z b) x = add (evalCoeffs a x) (mul z (evalCoeffs b x)) := by
  match a, b, h with
  | [], [], _ => simp only [lin, List.zipWith_nil_left, evalCoeffs, mul_zero, add_zero]
  | x1 :: a, y1 :: b, h =>
    have ih := evalCoeffs_lin a b z x (by simpa using h)
    simp only [lin, List.zipWith_cons_cons, evalCoeffs] at ih ⊢
    rw [ih]
    field_alg

theorem headD_lin (a : List F) (z : F) (b : List F) (h : a.length = b.length) :
    (lin a z b).headD zero = add (a.headD zero) (mul z (b.headD zero)) := by
  match a, b, h with
  | [], [], _ => simp only [lin, List.zipWith_nil_left, List.headD_nil, mul_zero, add_zero]
  | _ :: _, _ :: _, _ => rfl

theorem mleC_lin (pt : List F) (z : F) (a b : List F) (h : a.length = b.length) :
    mleC (lin a z b) pt = add (mleC a pt) (mul z (mleC b pt)) := by
  simp only [mleC]
  rw [foldCs_lin pt z a b h, headD_lin _ _ _ (foldCs_length_eq pt a b h)]

theorem wsum_cons (nv : Nat) (t : Term F) (terms : List (Term F)) (rAll c : List F) :
    wsum nv (t :: terms) rAll c = add (termVal nv rAll c t) (wsum nv terms rAll c) := rfl

theorem wsum_lin (nv : Nat) (terms : List (Term F)) (rAll : List F) (z : F) (a b : List F)
    (h : a.length = b.length) :
    wsum nv terms rAll (lin a z b) = add (wsum nv terms rAll a) (mul z (wsum nv terms rAll b)) := by
  induction terms with
  | nil => simp only [wsum, List.map_nil, List.foldr_nil, mul_zero, add_zero]
  | cons t ts ih =>
    simp only [wsum_cons, ih, termVal, mleC_lin _ z a b h]
    field_alg

/-! ## The round polynomial -/

/-- Every term entered at or before `J` bound variables with a point over the variables that
were unbound then, of `m` in all. -/
def TermsOk (m J : Nat) (terms : List (Term F)) : Prop :=
  ∀ t ∈ terms, t.offset ≤ J ∧ t.point.length + t.offset = m

theorem termsOk_nil (m J : Nat) : TermsOk m J ([] : List (Term F)) := by
  intro t ht; cases ht

theorem termsOk_mono {m J J' : Nat} {terms : List (Term F)} (h : TermsOk m J terms) (hJ : J ≤ J') :
    TermsOk m J' terms := by
  intro t ht
  exact ⟨Nat.le_trans (h t ht).1 hJ, (h t ht).2⟩

theorem termsOk_append {m J : Nat} {t1 t2 : List (Term F)} (h1 : TermsOk m J t1) (h2 : TermsOk m J t2) :
    TermsOk m J (t1 ++ t2) := by
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact h1 t h
  · exact h2 t h

theorem termsOk_mkTerms (m J : Nat) (c g : F) (pts : List (List F)) (hJ : J ≤ m)
    (h : ∀ p ∈ pts, p.length = m - J) : TermsOk m J (mkTerms c g J pts) := by
  induction pts generalizing c with
  | nil => exact termsOk_nil m J
  | cons p ps ih =>
    intro t ht
    simp only [mkTerms, List.mem_cons] at ht
    rcases ht with rfl | ht
    · have := h p List.mem_cons_self
      exact ⟨Nat.le_refl _, by simp only; omega⟩
    · exact ih (mul c g) (fun q hq => h q (List.mem_cons_of_mem _ hq)) t ht

/-- The even-index entries of a coefficient list. -/
def evenC : List F → List F
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: evenC rest

/-- The odd-index entries, with a zero for a missing last one. -/
def oddC : List F → List F
  | [] => []
  | [_] => [zero]
  | _ :: b :: rest => b :: oddC rest

theorem length_evenC_oddC (c : List F) : (evenC c).length = (oddC c).length := by
  match c with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: rest => simp only [evenC, oddC, List.length_cons, length_evenC_oddC rest]

/-- Binding variable `0` at `X` is `even + X odd`. -/
theorem foldC_eq_lin (X : F) (c : List F) : foldC X c = lin (evenC c) X (oddC c) := by
  match c with
  | [] => rfl
  | [a] => simp only [foldC, evenC, oddC, lin, List.zipWith_cons_cons, List.zipWith_nil_left, mul_zero, add_zero]
  | a :: b :: rest =>
    have ih := foldC_eq_lin X rest
    simp only [foldC, evenC, oddC, lin, List.zipWith_cons_cons] at ih ⊢
    rw [ih]

/-- `c(x) = c_even(x^2) + x c_odd(x^2)`, with the halves as lists. -/
theorem evalCoeffs_even_odd (c : List F) (x : F) :
    evalCoeffs c x = add (evalCoeffs (evenC c) (mul x x)) (mul x (evalCoeffs (oddC c) (mul x x))) := by
  rw [← evalCoeffs_foldC c x, foldC_eq_lin, evalCoeffs_lin _ _ _ _ (length_evenC_oddC c)]

theorem eqEval_snoc (a b : List F) (p x : F) (h : a.length = b.length) :
    eqEval (a ++ [p]) (b ++ [x]) = mul (eqEval a b) (eq1 p x) := by
  match a, b, h with
  | [], [], _ => simp only [List.nil_append, eqEval, mul_one, one_mul]
  | a0 :: a, b0 :: b, h =>
    have ih := eqEval_snoc a b p x (by simpa using h)
    simp only [List.cons_append, eqEval, ih, mul_assoc]

/-- One term's part of the round polynomial. -/
theorem termVal_round (m : Nat) (rAll U : List F) (t : Term F) (hJ : rAll.length < m)
    (hoff : t.offset ≤ rAll.length) (hlen : t.point.length + t.offset = m) :
    ∃ b0 b1 b2 : F,
      (∀ X : F, termVal (m - (rAll.length + 1)) (rAll ++ [X]) (foldC X U) t = evalCoeffs [b0, b1, b2] X)
      ∧ add (evalCoeffs [b0, b1, b2] zero) (evalCoeffs [b0, b1, b2] one) = termVal (m - rAll.length) rAll U t := by
  obtain ⟨c, off, pt⟩ := t
  simp only at hoff hlen
  have hsplit : pt = pt.take (rAll.length - off) ++ pt.drop (rAll.length - off) := (List.take_append_drop _ _).symm
  have hdl : (pt.drop (rAll.length - off)).length = m - rAll.length := by rw [List.length_drop]; omega
  generalize hhd : pt.take (rAll.length - off) = hd at hsplit
  have hhdl : hd.length = rAll.length - off := by rw [← hhd, List.length_take]; omega
  match htl : pt.drop (rAll.length - off), hdl with
  | [], h => simp at h; omega
  | p :: tl, _ =>
    rw [htl] at hsplit
    have hptl : pt.length = hd.length + (tl.length + 1) := by rw [hsplit]; simp
    have e1 : pt.length - (m - rAll.length) = hd.length := by omega
    have e2 : pt.length - (m - (rAll.length + 1)) = hd.length + 1 := by omega
    have t1 : pt.take hd.length = hd := by rw [hsplit]; simp
    have d1 : pt.drop hd.length = p :: tl := by rw [hsplit]; simp
    have hs2 : pt = (hd ++ [p]) ++ tl := by rw [hsplit]; simp
    have t2 : pt.take (hd.length + 1) = hd ++ [p] := by rw [hs2]; exact List.take_left' (by simp)
    have d2 : pt.drop (hd.length + 1) = tl := by rw [hs2]; exact List.drop_left' (by simp)
    have hrd : ∀ X : F, (rAll ++ [X]).drop off = rAll.drop off ++ [X] := fun X =>
      List.drop_append_of_le_length hoff
    have hrl : hd.length = (rAll.drop off).length := by rw [List.length_drop]; exact hhdl
    refine ⟨mul (mul c (eqEval hd (rAll.drop off))) (mul (sub one p) (mleC (evenC U) tl)),
      mul (mul c (eqEval hd (rAll.drop off)))
        (add (mul (sub one p) (mleC (oddC U) tl)) (mul (sub (add p p) one) (mleC (evenC U) tl))),
      mul (mul c (eqEval hd (rAll.drop off))) (mul (sub (add p p) one) (mleC (oddC U) tl)), ?_, ?_⟩
    · intro X
      simp only [termVal, e2, t2, d2, hrd X]
      rw [eqEval_snoc _ _ _ _ hrl, foldC_eq_lin, mleC_lin _ _ _ _ (length_evenC_oddC U)]
      simp only [eq1, evalCoeffs]
      field_alg
    · simp only [termVal, e1, t1, d1]
      rw [mleC_cons, foldC_eq_lin, mleC_lin _ _ _ _ (length_evenC_oddC U)]
      simp only [evalCoeffs]
      field_alg

/-- **The round polynomial.** With `rAll.length < m` variables bound, binding one more at `X`
makes the weighted sum of any polynomial `U` a polynomial `h` of degree at most two in `X`, with
`h(0) + h(1)` the weighted sum before. -/
theorem wsum_round (m : Nat) (terms : List (Term F)) (rAll U : List F) (hJ : rAll.length < m)
    (hT : TermsOk m rAll.length terms) :
    ∃ h : List F, h.length = 3
      ∧ (∀ X : F, wsum (m - (rAll.length + 1)) terms (rAll ++ [X]) (foldC X U) = evalCoeffs h X)
      ∧ add (evalCoeffs h zero) (evalCoeffs h one) = wsum (m - rAll.length) terms rAll U := by
  suffices h : ∃ a0 a1 a2 : F,
      (∀ X : F, wsum (m - (rAll.length + 1)) terms (rAll ++ [X]) (foldC X U) = evalCoeffs [a0, a1, a2] X)
      ∧ add (evalCoeffs [a0, a1, a2] zero) (evalCoeffs [a0, a1, a2] one) = wsum (m - rAll.length) terms rAll U by
    obtain ⟨a0, a1, a2, h1, h2⟩ := h
    exact ⟨[a0, a1, a2], rfl, h1, h2⟩
  induction terms with
  | nil =>
    refine ⟨zero, zero, zero, fun X => ?_, ?_⟩
    · simp only [wsum, List.map_nil, List.foldr_nil, evalCoeffs, mul_zero, add_zero]
    · simp only [wsum, List.map_nil, List.foldr_nil, evalCoeffs, mul_zero, add_zero]
  | cons t ts ih =>
    obtain ⟨a0, a1, a2, h1, h2⟩ := ih (fun s hs => hT s (List.mem_cons_of_mem _ hs))
    obtain ⟨b0, b1, b2, g1, g2⟩ := termVal_round m rAll U t hJ (hT t List.mem_cons_self).1 (hT t List.mem_cons_self).2
    refine ⟨add b0 a0, add b1 a1, add b2 a2, fun X => ?_, ?_⟩
    · rw [wsum_cons, h1 X, g1 X]
      simp only [evalCoeffs]
      field_alg
    · rw [wsum_cons, ← h2, ← g2]
      simp only [evalCoeffs]
      field_alg

/-- The verifier's step is the value at `r` of the quadratic it reads off `(c0, c2)` and the claim. -/
theorem quadStep_eval (σ c0 c2 r : F) :
    quadStep σ c0 c2 r = evalCoeffs [c0, sub (sub (sub σ c0) c0) c2, c2] r := by
  simp only [quadStep, evalCoeffs]
  field_alg

/-- That quadratic's values at `0` and `1` add up to the claim. -/
theorem quad_sum (σ c0 c2 : F) :
    add (evalCoeffs [c0, sub (sub (sub σ c0) c0) c2, c2] zero)
      (evalCoeffs [c0, sub (sub (sub σ c0) c0) c2, c2] one) = σ := by
  simp only [evalCoeffs]
  field_alg

/-! ## New terms -/

theorem wsum_nil (nv : Nat) (rAll c : List F) : wsum nv ([] : List (Term F)) rAll c = zero := rfl

theorem wsum_append (nv : Nat) (t1 t2 : List (Term F)) (rAll c : List F) :
    wsum nv (t1 ++ t2) rAll c = add (wsum nv t1 rAll c) (wsum nv t2 rAll c) := by
  induction t1 with
  | nil => rw [List.nil_append, wsum_nil, zero_add]
  | cons t ts ih => rw [List.cons_append, wsum_cons, wsum_cons, ih, add_assoc]

/-- Terms whose points cover exactly the unbound variables weigh the polynomial's values there. -/
theorem wsum_mkTerms (nv : Nat) (c g : F) (off : Nat) (pts : List (List F)) (rAll U : List F)
    (h : ∀ p ∈ pts, p.length = nv) :
    wsum nv (mkTerms c g off pts) rAll U = combine c g (pts.map (mleC U)) := by
  induction pts generalizing c with
  | nil => rfl
  | cons p ps ih =>
    have hp := h p List.mem_cons_self
    simp only [mkTerms, wsum_cons, List.map_cons, combine, ih (mul c g) (fun q hq => h q (List.mem_cons_of_mem _ hq))]
    simp only [termVal, hp, Nat.sub_self, List.take_zero, List.drop_zero, eqEval, mul_one]

theorem combine_eq (c g : F) (vs : List F) : combine c g vs = mul c (evalCoeffs vs g) := by
  induction vs generalizing c with
  | nil => simp only [combine, evalCoeffs, mul_zero]
  | cons v vs ih =>
    simp only [combine, evalCoeffs, ih]
    field_alg

theorem combine_append (c g : F) (a b : List F) :
    combine c g (a ++ b) = add (combine c g a) (combine (mul c (ringPow g a.length)) g b) := by
  induction a generalizing c with
  | nil => simp only [List.nil_append, combine, List.length_nil, ringPow, mul_one, zero_add]
  | cons v vs ih =>
    simp only [List.cons_append, combine, ih, List.length_cons, ringPow, add_assoc, mul_assoc]

/-- The difference of two combinations is the combination of the differences. -/
theorem combine_sub (c g : F) (a b : List F) (h : a.length = b.length) :
    sub (combine c g a) (combine c g b) = combine c g (List.zipWith sub a b) := by
  match a, b, h with
  | [], [], _ => simp only [combine, List.zipWith_nil_left, sub_self]
  | x :: a, y :: b, h =>
    have ih := combine_sub (mul c g) g a b (by simpa using h)
    simp only [combine, List.zipWith_cons_cons, ← ih]
    field_alg

#assert_std_axioms wsum_round mleC_powPoint wsum_lin wsum_mkTerms combine_eq combine_sub quadStep_eval quad_sum

end Dsig.Crypto.Whir
