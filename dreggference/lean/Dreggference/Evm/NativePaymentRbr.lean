-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.NativePaymentSound
import Dreggference.Evm.P3SoundnessBudget
import Dreggference.Evm.RowError

/-!
# The S03 and ExitP verifier, one draw at a time

`NativePaymentSound.prefix_sound` counts whole tapes. Here the same verifier (`accept P z A n`: `n`
coordinates of the equality point, the gate sum-check over `n` rounds, the two projection challenges,
the wiring sum-check over `n + 1` rounds) is followed draw by draw, as `P3SoundnessBudget` and
`RowError` ask.

**The state** (`clean`). A prefix of the tape is clean while the statement it has reduced to is still
false: the gate defects restricted to the coordinates drawn so far are not all zero; the gate sum-check's
claim is not the true partial sum; the prover's endpoint is not the table's, then the two still differ
after the first projection, then after the second; the wiring sum-check's claim is not the true partial
sum.

* `clean_nil`: a table with a defect starts clean.
* `clean_step`: at a clean prefix of length `i`, a nonzero polynomial of degree at most `ledger n i`,
  fixed before the draw, has every draw that leaves the prefix unclean among its roots. The polynomial is
  the restricted defect along the next coordinate, the prover's round polynomial less the true one, or
  the difference of the two endpoints' projections.
* `clean_end`: a clean tape is refused.

`ledger_eq`: `ledger` is `P3SoundnessBudget.Relation.degree` at S03's and ExitP's widths. From these:
`covered`, the per-prefix cover of `P3SoundnessBudget` for the game of this verifier (its later rounds,
the opening's, by the opening's own bound), with the budget at Everyday80 (`native_everyday`); and
`defects`, `RowError.Defects` for the tree of this verifier over the 320-bit tower, with its count
(`native_tree_count`).
-/

namespace Dreggference.Evm.NativePaymentRbr
set_option autoImplicit false
open Dsig.Piop Dsig.Piop.Twist CommRingOps LawfulCommRing
open Dreggference.Evm.NativePaymentSound

variable {R : Type} [LawfulIntegralDomain R] [DecidableEq R]

/-! ## Witnesses -/

/-- A nonzero polynomial of degree at most `d` whose non-roots all satisfy `next`. -/
def Witness (d : Nat) (next : R → Prop) : Prop :=
  ∃ p : UniPoly R, p.coeffs.length ≤ d + 1 ∧ (∃ c ∈ p.coeffs, c ≠ zero) ∧
    ∀ x, p.eval x ≠ zero → next x

omit [DecidableEq R] in
theorem Witness.always {d : Nat} {next : R → Prop} (h : ∀ x, next x) : Witness d next :=
  ⟨⟨[one]⟩, Nat.succ_le_succ (Nat.zero_le d),
    ⟨one, List.mem_singleton_self _, fun e => LawfulIntegralDomain.zero_ne_one e.symm⟩, fun x _ => h x⟩

omit [DecidableEq R] in
theorem Witness.mono {d d' : Nat} {next next' : R → Prop} (h : Witness d next) (hd : d ≤ d')
    (hn : ∀ x, next x → next' x) : Witness d' next' := by
  obtain ⟨p, len, nz, keep⟩ := h
  exact ⟨p, by omega, nz, fun x hx => hn x (keep x hx)⟩

omit [DecidableEq R] in
/-- The difference of two polynomials of degree at most `d`, when one of its coefficients is not zero. -/
theorem Witness.ofSub {d : Nat} {next : R → Prop} (p q : UniPoly R)
    (hp : p.coeffs.length ≤ d + 1) (hq : q.coeffs.length ≤ d + 1)
    (nz : ∃ c ∈ (p.sub q).coeffs, c ≠ zero) (h : ∀ x, p.eval x ≠ q.eval x → next x) :
    Witness d next := by
  refine ⟨p.sub q, Nat.le_trans (UniPoly.subCoeffs_length_le _ _) (by omega), nz, fun x hx => h x ?_⟩
  intro e
  apply hx
  rw [UniPoly.eval_sub, e, LawfulCommRing.sub_self]

omit [DecidableEq R] in
/-- The difference of two polynomials of degree at most `d` that differ at one point. -/
theorem Witness.differ {d : Nat} {next : R → Prop} (p q : UniPoly R)
    (hp : p.coeffs.length ≤ d + 1) (hq : q.coeffs.length ≤ d + 1) {x₀ : R} (ne : p.eval x₀ ≠ q.eval x₀)
    (h : ∀ x, p.eval x ≠ q.eval x → next x) : Witness d next := by
  refine Witness.ofSub p q hp hq ?_ h
  apply Classical.byContradiction
  intro none
  apply ne
  apply LawfulCommRing.eq_of_sub_eq_zero
  rw [← UniPoly.eval_sub]
  exact UniPoly.evalCoeffs_eq_zero_of_all_zero x₀ _ fun c hc =>
    Classical.byContradiction fun hc' => none ⟨c, hc, hc'⟩

/-! ## The rounds -/

/-- **A coordinate of the equality point.** While the defects restricted to the coordinates drawn
so far are not all zero, the restriction along the next coordinate at one Boolean point of the rest
is a nonzero line, and off its root they stay not all zero. -/
theorem zero_witness (v : Nat → R) (n : Nat) (pref : List R) (hlen : pref.length < n)
    (dead : allZero (foldAll v pref) (n - pref.length) = false) :
    Witness 1 fun x => allZero (foldAll v (pref ++ [x])) (n - (pref ++ [x]).length) = false := by
  obtain ⟨m, hm⟩ : ∃ m, n - pref.length = m + 1 := ⟨n - pref.length - 1, by omega⟩
  have hm' : ∀ r : R, n - (pref ++ [r]).length = m := fun r => by
    simp only [List.length_append, List.length_cons, List.length_nil]; omega
  rw [hm] at dead
  obtain ⟨x, hx, hxne⟩ : ∃ x, x < 2 ^ (m + 1) ∧ foldAll v pref x ≠ zero := by
    apply Classical.byContradiction
    intro hne
    have : allZero (foldAll v pref) (m + 1) = true := (allZero_iff _ _).mpr fun x hx =>
      Classical.byContradiction fun h => hne ⟨x, hx, h⟩
    rw [this] at dead
    exact absurd dead (by decide)
  let w := foldAll v pref
  let j := x / 2
  have hj : j < 2 ^ m := by
    have : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
    show x / 2 < 2 ^ m
    omega
  let p : UniPoly R := ⟨[w (2 * j), sub (w (2 * j + 1)) (w (2 * j))]⟩
  have hp : ∀ r, p.eval r = foldLow w r j := fun r => by
    show add (w (2 * j)) (mul r (add (sub (w (2 * j + 1)) (w (2 * j))) (mul r zero))) = _
    rw [LawfulCommRing.mul_zero, add_zero]
    rfl
  refine ⟨p, Nat.le_refl 2, ?_, fun r hr => ?_⟩
  · by_cases h0 : w (2 * j) = zero
    · refine ⟨sub (w (2 * j + 1)) (w (2 * j)), by simp [p], ?_⟩
      rw [h0, LawfulCommRing.sub_zero]
      intro h1
      rcases (by omega : x = 2 * j ∨ x = 2 * j + 1) with hx' | hx'
      · exact hxne (by show w x = zero; rw [hx']; exact h0)
      · exact hxne (by show w x = zero; rw [hx']; exact h1)
    · exact ⟨w (2 * j), by simp [p], h0⟩
  · show allZero (foldAll v (pref ++ [r])) (n - (pref ++ [r]).length) = false
    rw [hm' r, foldAll_snoc]
    cases h : allZero (foldLow (foldAll v pref) r) m with
    | false => rfl
    | true => exact absurd ((allZero_iff _ _).mp h j hj) fun e => hr (by rw [hp]; exact e)

omit [DecidableEq R] in
/-- **A round of a sum-check carried by `run`.** If the claim after `pref` is not the true partial
sum, the prover's round polynomial and the true one differ at `0` or at `1`, and off the roots of
their difference the next claim is not the next true partial sum. -/
theorem run_witness (two : ∀ x : R, add x x = zero) {D : Nat → Nat} (f : Stream R D) (s : R)
    (Tsum : List R → R) (pref : List R) (g : UniPoly R)
    (hg : ∀ x, g.eval x = Tsum (pref ++ [x])) (hdeg : g.coeffs.length ≤ D pref.length + 1)
    (hsum : Tsum pref = add (Tsum (pref ++ [zero])) (Tsum (pref ++ [one])))
    (dead : run f.send [] s pref ≠ Tsum pref) :
    Witness (D pref.length) fun x => run f.send [] s (pref ++ [x]) ≠ Tsum (pref ++ [x]) := by
  let E := expand (f.send pref) (run f.send [] s pref)
  have hE : E.coeffs.length ≤ D pref.length + 1 := by
    show (f.send pref).hi.length + 2 ≤ D pref.length + 1
    have := f.degree pref
    omega
  have step : ∀ x, run f.send [] s (pref ++ [x]) = E.eval x := fun x => by
    rw [run_snoc, List.nil_append]
  have keep : ∀ x, E.eval x ≠ g.eval x → run f.send [] s (pref ++ [x]) ≠ Tsum (pref ++ [x]) :=
    fun x hx => by rw [step, ← hg]; exact hx
  by_cases h0 : E.eval zero = g.eval zero
  · have h1 : E.eval one ≠ g.eval one := by
      intro h1
      apply dead
      rw [← expand_sum two (f.send pref) (run f.send [] s pref)]
      show add (E.eval zero) (E.eval one) = Tsum pref
      rw [h0, h1, hg, hg, ← hsum]
    exact Witness.differ E g hE hdeg h1 keep
  · exact Witness.differ E g hE hdeg h0 keep

/-- **The first projection.** Endpoints that differ in `m` differ at every `γ`; endpoints with one
`m` differ in `a`, `b` or `c`, and then their quadratics in `γ` differ off at most two roots. -/
theorem gamma_witness (x y : Endpoint R) (h : x ≠ y) : Witness 2 fun g => gammaBad x y g = false := by
  by_cases hm : x.m = y.m
  · have hn : ∃ c ∈ ([sub x.a y.a, sub x.b y.b, sub x.c y.c]), c ≠ zero := by
      by_cases ha : x.a = y.a
      · by_cases hb : x.b = y.b
        · have hc : x.c ≠ y.c := by
            intro eq
            cases x; cases y
            simp_all
          exact ⟨sub x.c y.c, by simp, mt (LawfulIntegralDomain.sub_eq_zero_iff _ _).mp hc⟩
        exact ⟨sub x.b y.b, by simp, mt (LawfulIntegralDomain.sub_eq_zero_iff _ _).mp hb⟩
      exact ⟨sub x.a y.a, by simp, mt (LawfulIntegralDomain.sub_eq_zero_iff _ _).mp ha⟩
    refine Witness.ofSub ⟨[x.a, x.b, x.c]⟩ ⟨[y.a, y.b, y.c]⟩ (Nat.le_refl _) (Nat.le_refl _) hn ?_
    intro g hg
    unfold gammaBad
    apply decide_eq_false
    rintro ⟨e, _⟩
    apply hg
    simpa only [abc, UniPoly.eval, UniPoly.evalCoeffs, mul_zero, add_zero] using e
  · exact Witness.always fun g => by unfold gammaBad; exact decide_eq_false fun h => hm h.2

/-- **The second projection.** After a good `γ`, the two projections are lines in `η` that differ. -/
theorem eta_witness (x y : Endpoint R) (g : R) (h : gammaBad x y g = false) :
    Witness 1 fun e => project x g e ≠ project y g e := by
  have hn : ∃ c ∈ ([sub (abc x g) (abc y g), sub x.m y.m]), c ≠ zero := by
    by_cases hm : x.m = y.m
    · have ha : abc x g ≠ abc y g := by
        intro he
        simp [gammaBad, he, hm] at h
      exact ⟨sub (abc x g) (abc y g), by simp, mt (LawfulIntegralDomain.sub_eq_zero_iff _ _).mp ha⟩
    exact ⟨sub x.m y.m, by simp, mt (LawfulIntegralDomain.sub_eq_zero_iff _ _).mp hm⟩
  refine Witness.ofSub ⟨[abc x g, x.m]⟩ ⟨[abc y g, y.m]⟩ (Nat.le_refl _) (Nat.le_refl _) hn ?_
  intro e he
  simpa only [project, UniPoly.eval, UniPoly.evalCoeffs, mul_zero, add_zero] using he

/-- The true partial sums of the gate sum-check at the equality point `r`. -/
def gateSum (P : Program R) (z : Nat → R) (r : List R) (n : Nat) (p : List R) : R :=
  boolSum (fun s => target P z r (p ++ s)) (n - p.length)

omit [DecidableEq R] in
theorem gateSum_nil (two : ∀ x : R, add x x = zero) (P : Program R) (z : Nat → R) (r : List R) :
    gateSum P z r r.length [] = mle (defect P z) r := by
  unfold gateSum
  simp only [List.nil_append, List.length_nil, Nat.sub_zero]
  exact gate_sum two P z r

omit [DecidableEq R] in
theorem gateSum_full (P : Program R) (z : Nat → R) (r : List R) {n : Nat} (u : List R)
    (hu : u.length = n) : gateSum P z r n u = target P z r u := by
  unfold gateSum
  rw [hu, Nat.sub_self, boolSum, List.append_nil]

omit [DecidableEq R] in
/-- **A round of the gate sum-check.** The true round polynomial is the one of degree `gateDeg`
that `dcube` and `dtarget` give. -/
theorem gate_witness (two : ∀ x : R, add x x = zero) {P : Program R} {z : Nat → R} {n : Nat}
    (law : Laws P z n) (A : Strategy R) (r u : List R) (hu : u.length < n)
    (dead : run (A.gates r).send [] zero u ≠ gateSum P z r n u) :
    Witness (gateDeg u.length) fun x =>
      run (A.gates r).send [] zero (u ++ [x]) ≠ gateSum P z r n (u ++ [x]) := by
  have hd : Deg (gateDeg u.length) (fun x => gateSum P z r n (u ++ [x])) := by
    unfold gateSum
    simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton]
    exact dcube (fun x s => target P z r (u ++ x :: s)) _
      (fun s => dtarget P z r u s (law.masks _ hu))
  obtain ⟨g, len, ev⟩ := hd
  refine run_witness two (A.gates r) zero (gateSum P z r n) u g ev len ?_ dead
  unfold gateSum
  rw [show n - u.length = (n - (u.length + 1)) + 1 by omega, boolSum]
  simp only [List.append_assoc, List.singleton_append, List.length_append, List.length_singleton]

/-- The true partial sums of a sum-check over a sum of products of tables. -/
def termSum (ts : List (Term R)) (N : Nat) (p : List R) : R :=
  cubeSum (foldTermsAll ts p) (N - p.length)

omit [DecidableEq R] in
theorem termSum_full (ts : List (Term R)) {N : Nat} (v : List R) (hv : v.length = N) :
    termSum ts N v = evalMle ts v := by
  unfold termSum
  rw [hv, Nat.sub_self, ← evalTerms_foldTermsAll]
  show add zero (evalTerms (foldTermsAll ts v) 0) = _
  rw [LawfulCommRing.zero_add]

omit [DecidableEq R] in
/-- **A round of the wiring sum-check**, with the true round polynomial `roundPoly`. -/
theorem term_witness (two : ∀ x : R, add x x = zero) {D : Nat → Nat} (ts : List (Term R))
    (valid : TermsValid ts) (deg : ∀ t, t ∈ ts → ∀ i, termDeg t i ≤ D i) (f : Stream R D) (s : R)
    (N : Nat) (v : List R) (hv : v.length < N) (dead : run f.send [] s v ≠ termSum ts N v) :
    Witness (D v.length) fun x => run f.send [] s (v ++ [x]) ≠ termSum ts N (v ++ [x]) := by
  refine run_witness two f s (termSum ts N) v (roundPoly (foldTermsAll ts v) (N - v.length - 1))
    (fun r => ?_) ?_ ?_ dead
  · show (roundPoly (foldTermsAll ts v) (N - v.length - 1)).eval r
      = cubeSum (foldTermsAll ts (v ++ [r])) (N - (v ++ [r]).length)
    rw [roundPoly_eval (foldTermsAll_valid v valid), foldTermsAll_snoc]
    congr 1
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega
  · exact roundPoly_length _ _ _ (fun t ht => by
      have := foldTermsAll_deg (D := D) v (s := 0)
        (fun t ht i => by rw [Nat.zero_add]; exact deg t ht i) t ht 0
      simpa only [Nat.zero_add, Nat.add_zero] using this)
  · obtain ⟨m, hm⟩ : ∃ m, N - v.length = m + 1 := ⟨N - v.length - 1, by omega⟩
    have e : ∀ r : R, N - (v ++ [r]).length = m := fun r => by
      simp only [List.length_append, List.length_cons, List.length_nil]; omega
    show cubeSum (foldTermsAll ts v) (N - v.length)
      = add (cubeSum (foldTermsAll ts (v ++ [zero])) (N - (v ++ [zero]).length))
          (cubeSum (foldTermsAll ts (v ++ [one])) (N - (v ++ [one]).length))
    rw [hm, e, e, cubeSum_succ, foldTermsAll_snoc, foldTermsAll_snoc]

/-! ## The verifier's state -/

section State
variable (P : Program R) (z : Nat → R) (A : Strategy R) (n : Nat)

/-- The equality point: the first `n` draws. -/
def ptR (t : List R) : List R := t.take n
/-- The gate sum-check's point: the next `n`. -/
def ptU (t : List R) : List R := (t.drop n).take n
/-- The first projection challenge. -/
def ptG (t : List R) : R := t.getD (2 * n) zero
/-- The second projection challenge. -/
def ptE (t : List R) : R := t.getD (2 * n + 1) zero
/-- The wiring sum-check's point: the rest. -/
def ptV (t : List R) : List R := t.drop (2 * n + 2)

/-- The wiring sum-check's claim and its summand, after the projections. -/
def wireClaim (t : List R) : R :=
  add (project (claim A (ptR n t) (ptU n t)) (ptG n t) (ptE n t))
    (P.constant (ptU n t) (ptG n t) (ptE n t))

def wireTerms (t : List R) : List (Term R) := wiring (P.weight (ptU n t) (ptG n t) (ptE n t)) z

/-- **The state of a prefix**: the statement it has reduced to is still false. -/
def clean (t : List R) : Bool :=
  if t.length ≤ n then !allZero (foldAll (defect P z) t) (n - t.length)
  else if t.length ≤ 2 * n then
    decide (run (A.gates (ptR n t)).send [] zero (t.drop n) ≠ gateSum P z (ptR n t) n (t.drop n))
  else if t.length = 2 * n + 1 then
    !gammaBad (claim A (ptR n t) (ptU n t)) (actual P z (ptU n t)) (ptG n t)
  else if t.length = 2 * n + 2 then
    decide (project (claim A (ptR n t) (ptU n t)) (ptG n t) (ptE n t) ≠
      project (actual P z (ptU n t)) (ptG n t) (ptE n t))
  else
    decide (run (A.wire (ptR n t) (ptU n t) (ptG n t) (ptE n t)).send [] (wireClaim P A n t) (ptV n t) ≠
      termSum (wireTerms P z n t) (n + 1) (ptV n t))

/-- The degree cap of draw `i`. -/
def ledger (i : Nat) : Nat :=
  if i < n then 1
  else if i < 2 * n then gateDeg (i - n)
  else if i = 2 * n then 2
  else if i = 2 * n + 1 then 1
  else wireDeg (i - (2 * n + 2))

theorem ledger_zero {i : Nat} (h : i < n) : ledger n i = 1 := by
  unfold ledger; rw [ite_eq_left h]

theorem ledger_gate {i : Nat} (h₁ : n ≤ i) (h₂ : i < 2 * n) : ledger n i = gateDeg (i - n) := by
  unfold ledger; rw [ite_eq_right (by omega), ite_eq_left h₂]

theorem ledger_gamma : ledger n (2 * n) = 2 := by
  unfold ledger; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem ledger_eta : ledger n (2 * n + 1) = 1 := by
  unfold ledger; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left rfl]

theorem ledger_wire {i : Nat} (h : 2 * n + 2 ≤ i) : ledger n i = wireDeg (i - (2 * n + 2)) := by
  unfold ledger
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

end State

/-! ### Prefixes and their parts -/

theorem take_snoc {α : Type} {t : List α} {x : α} {k : Nat} (hk : k ≤ t.length) : (t ++ [x]).take k = t.take k :=
  List.take_append_of_le_length hk

theorem drop_snoc {α : Type} {t : List α} {x : α} {k : Nat} (hk : k ≤ t.length) :
    (t ++ [x]).drop k = t.drop k ++ [x] :=
  List.drop_append_of_le_length hk

omit [DecidableEq R] in
theorem getD_snoc_lt {t : List R} {x : R} {k : Nat} (hk : k < t.length) :
    (t ++ [x]).getD k zero = t.getD k zero := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

omit [DecidableEq R] in
theorem getD_snoc_eq {t : List R} {x : R} {k : Nat} (hk : k = t.length) :
    (t ++ [x]).getD k zero = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hk, Nat.sub_self]
  rfl

section Parts
variable {n : Nat} {t : List R} {x : R}

omit [LawfulIntegralDomain R] [DecidableEq R] in
theorem ptR_snoc (h : n ≤ t.length) : ptR n (t ++ [x]) = ptR n t := take_snoc h

omit [LawfulIntegralDomain R] [DecidableEq R] in
theorem ptU_snoc (h : 2 * n ≤ t.length) : ptU n (t ++ [x]) = ptU n t := by
  unfold ptU
  rw [drop_snoc (by omega), take_snoc (by rw [List.length_drop]; omega)]

omit [DecidableEq R] in
theorem ptG_snoc (h : 2 * n < t.length) : ptG n (t ++ [x]) = ptG n t := getD_snoc_lt h

omit [DecidableEq R] in
theorem ptE_snoc (h : 2 * n + 1 < t.length) : ptE n (t ++ [x]) = ptE n t := getD_snoc_lt h

omit [LawfulIntegralDomain R] [DecidableEq R] in
theorem ptV_snoc (h : 2 * n + 2 ≤ t.length) : ptV n (t ++ [x]) = ptV n t ++ [x] := drop_snoc h

end Parts

/-! ### The three properties -/

section Rbr
variable {P : Program R} {z : Nat → R} (A : Strategy R) {n : Nat}

/-- **A table with a defect starts clean.** -/
theorem clean_nil (bad : ∃ i, i < 2 ^ n ∧ defect P z i ≠ zero) : clean P z A n [] = true := by
  unfold clean
  rw [ite_eq_left (show ([] : List R).length ≤ n from Nat.zero_le n)]
  obtain ⟨i, hi, hne⟩ := bad
  cases h : allZero (foldAll (defect P z) []) (n - ([] : List R).length) with
  | false => rfl
  | true => exact absurd ((allZero_iff _ _).mp h i (by simpa using hi)) hne

theorem clean_zero (t : List R) (h : t.length ≤ n) :
    clean P z A n t = !allZero (foldAll (defect P z) t) (n - t.length) := by
  unfold clean; rw [ite_eq_left h]

theorem clean_gate (t : List R) (h₁ : n < t.length) (h₂ : t.length ≤ 2 * n) :
    clean P z A n t =
      decide (run (A.gates (ptR n t)).send [] zero (t.drop n) ≠ gateSum P z (ptR n t) n (t.drop n)) := by
  unfold clean; rw [ite_eq_right (by omega), ite_eq_left h₂]

theorem clean_gamma (t : List R) (h : t.length = 2 * n + 1) :
    clean P z A n t = !gammaBad (claim A (ptR n t) (ptU n t)) (actual P z (ptU n t)) (ptG n t) := by
  unfold clean; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]

theorem clean_eta (t : List R) (h : t.length = 2 * n + 2) :
    clean P z A n t = decide (project (claim A (ptR n t) (ptU n t)) (ptG n t) (ptE n t) ≠
      project (actual P z (ptU n t)) (ptG n t) (ptE n t)) := by
  unfold clean
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left h]

theorem clean_wire (t : List R) (h : 2 * n + 2 < t.length) :
    clean P z A n t =
      decide (run (A.wire (ptR n t) (ptU n t) (ptG n t) (ptE n t)).send [] (wireClaim P A n t) (ptV n t) ≠
        termSum (wireTerms P z n t) (n + 1) (ptV n t)) := by
  unfold clean
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

omit [DecidableEq R] in
/-- A clean prefix with the gate point complete: the prover's endpoint is not the table's. -/
theorem wrong_endpoint (two : ∀ x : R, add x x = zero) (r u : List R) (hu : u.length = n)
    (dead : run (A.gates r).send [] zero u ≠ gateSum P z r n u) : claim A r u ≠ actual P z u := by
  intro heq
  apply dead
  rw [gateSum_full P z r u hu]
  unfold target
  rw [← heq, claim, infer_terminal two]

omit [DecidableEq R] in
/-- After the projections, the wiring sum-check starts from a false claim. -/
theorem wire_start (law : Laws P z n) (r u : List R) (hu : u.length = n) (g e : R)
    (wrong : project (claim A r u) g e ≠ project (actual P z u) g e) :
    add (project (claim A r u) g e) (P.constant u g e) ≠
      cubeSum (wiring (P.weight u g e) z) (n + 1) := by
  rw [wiring_sum, ← law.transpose u hu g e]
  exact fun h => wrong (add_right_cancel h)

/-- **At a clean prefix, one polynomial fixed before the draw has every draw that ends the state among
its roots**, of degree at most `ledger n i` at draw `i`. -/
theorem clean_step (two : ∀ x : R, add x x = zero) (law : Laws P z n) (hn : 0 < n) (t : List R)
    (ht : clean P z A n t = true) (hlen : t.length < 3 * n + 3) :
    Witness (ledger n t.length) fun x => clean P z A n (t ++ [x]) = true := by
  have len1 : ∀ x : R, (t ++ [x]).length = t.length + 1 := fun x => by simp
  by_cases h1 : t.length < n
  · -- a coordinate of the equality point
    rw [clean_zero A t (by omega)] at ht
    have hw := zero_witness (defect P z) n t h1 (by simpa using ht)
    refine hw.mono (Nat.le_of_eq (ledger_zero n h1).symm) fun x hx => ?_
    rw [clean_zero A _ (by rw [len1]; omega), hx]; rfl
  by_cases h2 : t.length = n
  · -- the gate sum-check's first round, from the defect at the full equality point
    rw [clean_zero A t (by omega), h2, Nat.sub_self] at ht
    have hmle : mle (defect P z) t ≠ zero := by
      intro e
      have : allZero (foldAll (defect P z) t) 0 = true :=
        (allZero_iff _ _).mpr fun i hi => by
          rw [show i = 0 by simpa using hi]; exact e
      rw [this] at ht
      exact absurd ht (by decide)
    have start : run (A.gates t).send [] zero [] ≠ gateSum P z t n [] := by
      show zero ≠ gateSum P z t n []
      rw [← h2, gateSum_nil two]
      exact Ne.symm hmle
    have hw := gate_witness two law A t [] hn start
    refine hw.mono (Nat.le_of_eq (by rw [ledger_gate n (by omega) (by omega), h2, Nat.sub_self] <;> rfl))
      fun x hx => ?_
    have rR : ptR n (t ++ [x]) = t := by rw [ptR_snoc (by omega)]; unfold ptR; rw [List.take_of_length_le (by omega)]
    have dU : (t ++ [x]).drop n = [x] := by rw [drop_snoc (by omega), ← h2, List.drop_length]; rfl
    rw [clean_gate A _ (by rw [len1]; omega) (by rw [len1]; omega), rR, dU]
    exact decide_eq_true hx
  by_cases h3 : t.length < 2 * n
  · -- a later round of the gate sum-check
    rw [clean_gate A t (by omega) (by omega)] at ht
    have hw := gate_witness two law A (ptR n t) (t.drop n) (by rw [List.length_drop]; omega)
      (of_decide_eq_true ht)
    refine hw.mono (Nat.le_of_eq (by rw [ledger_gate n (by omega) h3, List.length_drop]))
      fun x hx => ?_
    rw [clean_gate A _ (by rw [len1]; omega) (by rw [len1]; omega), ptR_snoc (by omega),
      drop_snoc (by omega)]
    exact decide_eq_true hx
  by_cases h4 : t.length = 2 * n
  · -- the first projection
    rw [clean_gate A t (by omega) (by omega)] at ht
    have hu : (t.drop n).length = n := by rw [List.length_drop]; omega
    have eU : ptU n t = t.drop n := by unfold ptU; rw [List.take_of_length_le (by omega)]
    have wrong := wrong_endpoint A two (ptR n t) (t.drop n) hu (of_decide_eq_true ht)
    refine (gamma_witness _ _ wrong).mono
      (Nat.le_of_eq (by rw [h4, ledger_gamma n]))
      fun x hx => ?_
    rw [clean_gamma A _ (by rw [len1]; omega), ptR_snoc (by omega), ptU_snoc (by omega), eU,
      ptG, getD_snoc_eq (by omega), hx]; rfl
  by_cases h5 : t.length = 2 * n + 1
  · -- the second projection
    rw [clean_gamma A t h5] at ht
    have hw := eta_witness _ _ (ptG n t) (by simpa using ht)
    refine hw.mono (Nat.le_of_eq (by rw [h5, ledger_eta n])) fun x hx => ?_
    rw [clean_eta A _ (by rw [len1]; omega), ptR_snoc (by omega), ptU_snoc (by omega),
      ptG_snoc (by omega), ptE, getD_snoc_eq (by omega)]
    exact decide_eq_true hx
  by_cases h6 : t.length = 2 * n + 2
  · -- the wiring sum-check's first round, from the projections
    rw [clean_eta A t h6] at ht
    have hu : (ptU n t).length = n := by unfold ptU; rw [List.length_take, List.length_drop]; omega
    have start := wire_start A law (ptR n t) (ptU n t) hu (ptG n t) (ptE n t) (of_decide_eq_true ht)
    have eV : ptV n t = [] := by unfold ptV; rw [← h6, List.drop_length]
    have hw := term_witness two (wireTerms P z n t)
      (wiring_valid _ _) (wiring_degree _ _) (A.wire (ptR n t) (ptU n t) (ptG n t) (ptE n t))
      (wireClaim P A n t) (n + 1) [] (by simp) (by
        show wireClaim P A n t ≠ cubeSum (wireTerms P z n t) (n + 1 - 0)
        exact start)
    refine hw.mono (Nat.le_of_eq (by rw [ledger_wire n (by omega), h6, Nat.sub_self] <;> rfl)) fun x hx => ?_
    rw [clean_wire A _ (by rw [len1]; omega)]
    unfold wireClaim wireTerms
    rw [ptR_snoc (by omega), ptU_snoc (by omega), ptG_snoc (by omega), ptE_snoc (by omega),
      ptV_snoc (by omega), eV]
    exact decide_eq_true hx
  · -- a later round of the wiring sum-check
    have h7 : 2 * n + 2 < t.length := by omega
    rw [clean_wire A t h7] at ht
    have hv : (ptV n t).length < n + 1 := by unfold ptV; rw [List.length_drop]; omega
    have hw := term_witness two (wireTerms P z n t)
      (wiring_valid _ _) (wiring_degree _ _) (A.wire (ptR n t) (ptU n t) (ptG n t) (ptE n t))
      (wireClaim P A n t) (n + 1) (ptV n t) hv (of_decide_eq_true ht)
    refine hw.mono (Nat.le_of_eq (by rw [ledger_wire n (by omega)]; unfold ptV; rw [List.length_drop]))
      fun x hx => ?_
    rw [clean_wire A _ (by rw [len1]; omega)]
    unfold wireClaim wireTerms
    rw [ptR_snoc (by omega), ptU_snoc (by omega), ptG_snoc (by omega), ptE_snoc (by omega),
      ptV_snoc (by omega)]
    exact decide_eq_true hx

/-- The verifier's decision, read through the parts of the tape. -/
theorem accept_parts (t : List R) :
    accept P z A n t = close P z A (ptR n t) (ptU n t) (ptG n t) (ptE n t) (ptV n t) := by
  unfold accept stage ptR ptU ptG ptE ptV
  simp only [List.drop_drop, List.headD_eq_head?_getD, List.head?_take, List.head?_drop,
    List.getD_eq_getElem?_getD]
  rw [show n + n = 2 * n by omega, show 2 * n + 1 + 1 = 2 * n + 2 by omega]
  rfl

/-- **A clean tape is refused.** -/
theorem clean_end (t : List R) (hlen : t.length = 3 * n + 3)
    (ht : clean P z A n t = true) : accept P z A n t = false := by
  rw [clean_wire A t (by omega)] at ht
  have hv : (ptV n t).length = n + 1 := by unfold ptV; rw [List.length_drop]; omega
  rw [termSum_full _ _ hv] at ht
  rw [accept_parts]
  unfold close closeAt
  apply decide_eq_false
  intro e
  apply of_decide_eq_true ht
  unfold wireClaim wireTerms
  rw [postpone, e]
  simp [wiring, evalMle, prodMle, Factor.full, one_mul, mul_one, add_zero]

end Rbr

/-! ## The degree ledger is `Relation.degree` -/

theorem ledger_eq (r : P3SoundnessBudget.Relation) (i : Nat) : ledger r.gateVars i = r.degree i := by
  cases r <;>
  · unfold ledger P3SoundnessBudget.Relation.degree P3SoundnessBudget.Relation.gateVars gateDeg wireDeg
    dsimp only
    repeat' split
    all_goals omega

theorem outer_eq (r : P3SoundnessBudget.Relation) : r.outer = 3 * r.gateVars + 3 := by
  cases r <;> rfl

/-! ## The per-prefix cover of `P3SoundnessBudget` -/

section Game
open Dsig.ConcreteSecurity

theorem ofDiv_mono {a b d : Nat} (h : a ≤ b) : Frac.ofDiv a d ≤ Frac.ofDiv b d := by
  unfold Frac.ofDiv
  split
  · rw [Frac.le_def]; exact Nat.mul_le_mul_right _ h
  · exact Frac.le_refl _

/-- The histories at draw `i`: a prover and the `i` draws so far. -/
abbrev History (R : Type) (i : Nat) := Strategy R × { t : List R // t.length = i }

/-- **The game of this verifier**, for one table `z` and draws uniform on `S`. Its first `3n + 3` rounds
are the verifier's: the transition at a history is the fraction of next draws that end a clean
prefix. The later rounds are the opening's (`pcsStep`), and `rom`, `qrom` the two final
probabilities of the hashed argument. -/
def game (S : List R) (P : Program R) (z : Nat → R) (n : Nat) {s : P3SoundnessBudget.Shape}
    (pcsStep : (i : Fin s.rounds) → History R i.val → Frac) (rom qrom : Frac) :
    P3SoundnessBudget.Game s where
  History i := History R i.val
  transition i h :=
    if i.val < 3 * n + 3 then
      Frac.ofDiv (S.filter fun x => clean P z h.1 n h.2.1 && !clean P z h.1 n (h.2.1 ++ [x])).length S.length
    else pcsStep i h
  rom := rom
  qrom := qrom

theorem gateVars_pos (r : P3SoundnessBudget.Relation) : 0 < r.gateVars := by cases r <;> decide

/-- **The per-prefix cover, for the game of this verifier.** At an outer draw, one polynomial of the
degree `Relation.degree` gives has every draw that ends a clean prefix among its roots
(`clean_step`); the later rounds are the opening's bound. -/
theorem covered (two : ∀ x : R, add x x = zero) {P : Program R} {z : Nat → R}
    {r : P3SoundnessBudget.Relation} (law : Laws P z r.gateVars) (S : List R) {s : P3SoundnessBudget.Shape}
    (pcsStep : (i : Fin s.rounds) → History R i.val → Frac) (rom qrom pcs : Frac)
    (pcsBound : ∀ i h, r.outer ≤ i.val → pcsStep i h ≤ pcs) :
    P3SoundnessBudget.Covered (game S P z r.gateVars pcsStep rom qrom) r S 1 pcs := by
  intro i h
  have hn := gateVars_pos r
  split
  · rename_i hi
    rw [outer_eq] at hi
    obtain ⟨A, t, ht⟩ := h
    show ∃ ps : List (UniPoly R), ps.length ≤ 1 ∧
      (∀ p ∈ ps, p.coeffs.length ≤ r.degree i.val + 1 ∧ ∃ c ∈ p.coeffs, c ≠ zero) ∧
      (if i.val < 3 * r.gateVars + 3 then
        Frac.ofDiv (S.filter fun x => clean P z A r.gateVars t && !clean P z A r.gateVars (t ++ [x])).length
          S.length
      else pcsStep i (A, ⟨t, ht⟩)) ≤ Frac.ofDiv (S.filter (P3SoundnessBudget.hits ps)).length S.length
    rw [ite_eq_left hi]
    by_cases hc : clean P z A r.gateVars t = true
    · obtain ⟨p, len, nz, keep⟩ := clean_step A two law hn t hc (by omega)
      refine ⟨[p], Nat.le_refl 1, fun q hq => ?_, ofDiv_mono (length_filter_mono S _ _ fun x _ hx => ?_)⟩
      · rw [List.mem_singleton.mp hq, ← ledger_eq, ← ht]
        exact ⟨len, nz⟩
      · have off : clean P z A r.gateVars (t ++ [x]) = false := by
          simpa only [hc, Bool.true_and, Bool.not_eq_true'] using hx
        have root : p.eval x = zero := Classical.byContradiction fun e => by
          rw [keep x e] at off; exact absurd off (by decide)
        simp [P3SoundnessBudget.hits, root]
    · refine ⟨[], Nat.zero_le 1, fun _ h => absurd h List.not_mem_nil, ofDiv_mono ?_⟩
      rw [List.filter_eq_nil_iff.mpr fun x _ => by simp [Bool.eq_false_iff.mpr hc]]
      exact Nat.zero_le _
  · rename_i hi
    show (if i.val < 3 * r.gateVars + 3 then _ else pcsStep i h) ≤ pcs
    rw [outer_eq] at hi
    rw [ite_eq_right hi]
    exact pcsBound i h (by rw [outer_eq]; omega)

/-- **The budget of this verifier at Everyday80**: `P3SoundnessBudget.everyday` with the cover proved.
What is left is the opening's bound and the reductions from the hashed transcript to this game. -/
theorem native_everyday (two : ∀ x : R, add x x = zero) {P : Program R} {z : Nat → R}
    {r : P3SoundnessBudget.Relation} (law : Laws P z r.gateVars) {S : List R} (hS : S.Nodup)
    (size : S.length = 2 ^ 192) {s : P3SoundnessBudget.Shape}
    (pcsStep : (i : Fin s.rounds) → History R i.val → Frac) (rom qrom pcs : Frac)
    (pcsBound : ∀ i h, r.outer ≤ i.val → pcsStep i h ≤ pcs)
    (red : P3SoundnessBudget.Reductions (game S P z r.gateVars pcsStep rom qrom) r .everyday80)
    (inner : pcs ≤ P3SoundnessBudget.cap .everyday80 s.rounds) :
    rom ≤ Frac.twoNeg 104 ∧ qrom ≤ Frac.twoNeg 80 :=
  by
  have cov := covered two law S pcsStep rom qrom pcs pcsBound
  have := P3SoundnessBudget.everyday red hS size cov (show 1 ≤ 2641896 by omega) inner
  exact this

end Game

/-! ## `RowError.Defects` for the tree of this verifier -/

section Tree
open Dsig.BinField

theorem two320 (x : BinExt320) : add x x = zero := by
  have padd_self : ∀ l : List GF2_64, padd l l = List.replicate l.length zero := by
    intro l
    induction l with
    | nil => rfl
    | cons a l ih =>
      have twice : add a a = zero := GF2_64.ext (Nat.xor_self a.val)
      rw [padd, ih, twice]
      rfl
  exact K.ext (by rw [K.add_val, padd_self, x.2, K.zero_val])

/-- The degree caps of the draws from `i` on, `k` of them. -/
def rest (n : Nat) : Nat → Nat → List Nat
  | _, 0 => []
  | i, k + 1 => ledger n i :: rest n (i + 1) k

theorem rest_s03 : (rest 22 0 69).sum = 138 ∧ (rest 22 0 69).length = 69 := by decide
theorem rest_exitP : (rest 20 0 63).sum = 126 ∧ (rest 20 0 63).length = 63 := by decide

variable {q : Nat}

/-- **The tree of this verifier** over `q` draws `draw`: from a prefix `t`, one branch for each next
draw, and at a full tape a leaf that records whether the verifier accepts it. -/
def tree (draw : Fin q → BinExt320) (P : Program BinExt320) (z : Nat → BinExt320) (A : Strategy BinExt320)
    (n : Nat) : List BinExt320 → (ds : List Nat) → RowError.Tree q ds
  | t, [] => .stop (accept P z A n t)
  | t, _ :: ds => .draw fun j => tree draw P z A n (t ++ [draw j]) ds

theorem defects_from (draw : Fin q → BinExt320) {P : Program BinExt320} {z : Nat → BinExt320} {n : Nat}
    (law : Laws P z n) (hn : 0 < n) (A : Strategy BinExt320) :
    ∀ (k : Nat) (t : List BinExt320) (i : Nat), t.length = i → i + k = 3 * n + 3 →
      clean P z A n t = true → RowError.Defects draw (tree draw P z A n t (rest n i k))
  | 0, t, i, hi, hk, hc => clean_end A t (by omega) hc
  | k + 1, t, i, hi, hk, hc => by
    obtain ⟨p, len, nz, keep⟩ := clean_step A two320 law hn t hc (by omega)
    rw [hi] at len
    exact ⟨p, len, nz, fun j hj =>
      defects_from draw law hn A k (t ++ [draw j]) (i + 1) (by simp [hi]) (by omega) (keep _ hj)⟩

/-- **The tree of this verifier has `Defects`** for a table with a defect: at each clean prefix the
witness of `clean_step`, and at a clean leaf a refusal. -/
theorem defects (draw : Fin q → BinExt320) {P : Program BinExt320} {z : Nat → BinExt320} {n : Nat}
    (law : Laws P z n) (hn : 0 < n) (A : Strategy BinExt320) (bad : ∃ i, i < 2 ^ n ∧ defect P z i ≠ zero) :
    RowError.Defects draw (tree draw P z A n [] (rest n 0 (3 * n + 3))) :=
  defects_from draw law hn A (3 * n + 3) [] 0 rfl (by omega) (clean_nil A bad)

/-- **The count of this verifier's accepting tapes**, through `RowError`: over `q` distinct draws, a
table with a defect is accepted on at most a `(Σ ledger) / q` fraction of the tapes, `138 / q` at
S03's width. -/
theorem native_tree_count (draw : Fin q → BinExt320) (inj : Function.Injective draw)
    {P : Program BinExt320} {z : Nat → BinExt320} {n : Nat} (law : Laws P z n) (hn : 0 < n)
    (A : Strategy BinExt320) (bad : ∃ i, i < 2 ^ n ∧ defect P z i ≠ zero) :
    q * RowError.count (tree draw P z A n [] (rest n 0 (3 * n + 3))) ≤
      (rest n 0 (3 * n + 3)).sum * q ^ (rest n 0 (3 * n + 3)).length :=
  RowError.adaptive_count _ (RowError.roots_cover draw inj _ (defects draw law hn A bad))

end Tree

end Dreggference.Evm.NativePaymentRbr
#print axioms Dreggference.Evm.NativePaymentRbr.clean_step
#print axioms Dreggference.Evm.NativePaymentRbr.clean_end
#print axioms Dreggference.Evm.NativePaymentRbr.covered
#print axioms Dreggference.Evm.NativePaymentRbr.native_everyday
#print axioms Dreggference.Evm.NativePaymentRbr.defects
#print axioms Dreggference.Evm.NativePaymentRbr.native_tree_count
