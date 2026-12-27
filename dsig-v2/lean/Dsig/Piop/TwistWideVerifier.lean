/-
# `Dsig.Piop.TwistWideVerifier` — the Twist verifier with one-hot digits

**Columns** (`WInst`): digit widths `cs` (`kappa = Σ cs`, `d = |cs|`), addresses `ra`, `wa` with
one-hot tables `RA i`, `WA i` for the digits wider than one bit (`Cols`), lane-bit word tables
`Lrv`, `Lwv`, `Linc` on `lw.length + tau` variables, and a public initial memory `init`.

**Prover** (`WProver`): every message is an arbitrary function of the challenges drawn before it.

**Verifier** (`Accepts`): `verify_mode` with `Mode::SOUND`, step by step.  The challenge tuple is

    r' (tau) · rho, sigma (kappa each) · g · (g₁, g₂) per one-hot column ·
    λ per digit bit of each one-hot column · first sum-check (kappa + tau) ·
    z per one-hot column · second sum-check (tau) · e (4) · lane rounds (6)

and the round messages are values at nodes (`scRunNodes`).  `ClaimsHold` is the list
`assemble_claims` returns: the digit claims at `(r_addr, r_cycle)` and `(r_addr, r2)`, the two
orthogonality claims per one-hot column at `(rho_i, r2)` and `(sigma_i, r2)`, the address bit
claims at `r'` and the lane claims.

The verifier's `linear` is written as a sum over the one-hot columns of their coefficient times
the matching digit evaluation; `wide_coefficients` puts the same coefficients at the columns'
digits and zero elsewhere.  Forms are the general-characteristic ones, as in
`Dsig.Piop.TwistEndToEnd`.

`batched_eq`: with the word, orthogonality and link values true, the first claim minus the cube
sum of the first sum-check is the batched defect combination of `twist_wide_zero_check`.
-/
import Dsig.Piop.TwistWideCycle

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing

namespace Wide

/-! ## 1. Columns, prover, challenge layout -/

/-- The committed columns of a Twist instance with digit widths `cs`, and the public data. -/
structure WInst (R : Type) where
  cs : List Nat
  τ : Nat
  init : Nat → R
  C : Cols R
  lw : List R
  Lrv : Nat → R
  Lwv : Nat → R
  Linc : Nat → R

/-- A prover strategy: each message as a function of the challenges drawn before it.  Per
one-hot column `p`: `orthLhs p` is `L_A`, `linkEvals p t` is `a_b~(r')` for bit `t` of its
digit, and `orthRho p`, `orthSig p` are `A~(rho_i, r2)`, `A~(sigma_i, r2)`. -/
structure WProver (R : Type) where
  wordEvals : List R → Nat → R
  orthLhs : List R → Nat → R
  linkEvals : List R → Nat → Nat → R
  main : List R → List R
  raEvals : List R → Nat → R
  waEvals : List R → Nat → R
  valEval : List R → R
  cycle : List R → List R
  waEvals2 : List R → Nat → R
  incEval2 : List R → R
  orthRho : List R → Nat → R
  orthSig : List R → Nat → R
  lane : List R → List R
  laneEvals : List R → Nat → R

namespace WInst

variable {R : Type} [LawfulField R] (I : WInst R)

/-- The committed data with the words read off the lane tables. -/
def data : WData R :=
  ⟨I.cs, I.τ, I.init, I.C, wordOf I.lw I.Lrv, wordOf I.lw I.Lwv, wordOf I.lw I.Linc⟩

def inc : Nat → R := wordOf I.lw I.Linc

/-- Challenges before `g`: `r'`, `rho`, `sigma`. -/
def o1 : Nat := I.τ + (I.cs.sum + I.cs.sum)
/-- End of the batching scalars. -/
def a1 : Nat := I.o1 + (1 + 2 * nwide I.cs + I.data.links)
/-- End of the first sum-check. -/
def a2 : Nat := I.a1 + (I.cs.sum + I.τ)
/-- End of the `z` weights. -/
def az : Nat := I.a2 + nwide I.cs
/-- End of the second sum-check. -/
def a3 : Nat := I.az + I.τ
/-- End of the lane scalars. -/
def a4 : Nat := I.a3 + 4
/-- End of the lane sum-check: all challenges. -/
def a5 : Nat := I.a4 + 6

/-- The committed table of one-hot column `p`. -/
def wTab (p : Nat) : Nat → R :=
  if (wcol I.cs p).1 then I.C.WA (wcol I.cs p).2 else I.C.RA (wcol I.cs p).2

end WInst

macro "woffs" : tactic => `(tactic| ((try simp only [WInst.o1, WInst.a1, WInst.a2, WInst.az,
  WInst.a3, WInst.a4, WInst.a5] at *) <;> omega))

/-! ## 2. The verifier -/

namespace V

section Verifier

variable {R : Type} [LawfulField R] [DecidableEq R]
variable (I : WInst R) (P : WProver R) (node : Nat → R)

def rp (u : List R) : List R := u.take I.τ
def rho (u : List R) : List R := seg u I.τ I.cs.sum
def sigma (u : List R) : List R := seg u (I.τ + I.cs.sum) I.cs.sum

def we (u : List R) (c : Nat) : R := P.wordEvals (u.take I.o1) c
def oL (u : List R) (p : Nat) : R := P.orthLhs (u.take I.o1) p
def lk (u : List R) (p t : Nat) : R := P.linkEvals (u.take I.o1) p t

/-- `g`. -/
def gch (u : List R) : R := (u.take I.a1).getD I.o1 zero
/-- `g₁` of one-hot column `p`. -/
def g1 (u : List R) (p : Nat) : R := (u.take I.a1).getD (I.o1 + 1 + 2 * p) zero
/-- `g₂` of one-hot column `p`. -/
def g2 (u : List R) (p : Nat) : R := (u.take I.a1).getD (I.o1 + 1 + 2 * p + 1) zero
/-- `λ` of bit `t` of one-hot column `p`. -/
def lam (u : List R) (p t : Nat) : R :=
  (u.take I.a1).getD (I.o1 + 1 + 2 * nwide I.cs + blkOff (fun q => wd I.cs (wcol I.cs q).2) p + t) zero
def batch (u : List R) : Batch R := ⟨gch I u, g1 I u, g2 I u, lam I u⟩

/-- `wide_claim`: per one-hot column `g₁ + g₂ L_A + Σ_t λ_t a_b~(r')`. -/
def wclaim (u : List R) : R :=
  sumTo (fun p => add (add (g1 I u p) (mul (g2 I u p) (oL I P u p)))
    (sumTo (fun t => mul (lam I u p t) (lk I P u p t)) (wd I.cs (wcol I.cs p).2))) (nwide I.cs)

/-- `read · word_evals[0] + write · (word_evals[1] - word_evals[2]) + wide_claim`. -/
def claim1 (u : List R) : R := add (add (we I P u 0) (mul (gch I u) (sub (we I P u 1) (we I P u 2))))
  (wclaim I P u)

def xa (u : List R) : List R := seg u I.a1 I.cs.sum
def yc (u : List R) : List R := seg u (I.a1 + I.cs.sum) I.τ
def pt1 (u : List R) : List R := seg u I.a1 (I.cs.sum + I.τ)
def raE (u : List R) (i : Nat) : R := P.raEvals (u.take I.a2) i
def waE (u : List R) (i : Nat) : R := P.waEvals (u.take I.a2) i
def valE (u : List R) : R := P.valEval (u.take I.a2)
def run1 (u : List R) : Option R :=
  scRunNodes node (fun pref => P.main (u.take I.a1 ++ pref)) (mainDegW I.cs) [] (claim1 I P u)
    (pt1 I u)

/-- The digit evaluation of one-hot column `p`. -/
def evOf (u : List R) (p : Nat) : R :=
  if (wcol I.cs p).1 then waE I P u (wcol I.cs p).2 else raE I P u (wcol I.cs p).2

/-- `linear`: per one-hot column, `Z_i(r_addr) (g₁ + g₂ q_i + Σ_t λ_t x_t)` times its digit
evaluation. -/
def linear (u : List R) : R :=
  sumTo (fun p => mul (wideCoefW I.cs (wcol I.cs p).2 (xa I u) (digPt I.cs (wcol I.cs p).2 (rho I u))
    (digPt I.cs (wcol I.cs p).2 (sigma I u)) (g1 I u p) (g2 I u p) (lam I u p)) (evOf I P u p))
    (nwide I.cs)

/-- `eq_points(r', r_cycle) · (rw · val_eval + linear)`. -/
def fin1 (u : List R) : R :=
  mul (eqPoints (rp I u) (yc I u))
    (add (mul (add (prodTo (raE I P u) I.cs.length) (mul (gch I u) (prodTo (waE I P u) I.cs.length)))
      (valE I P u)) (linear I P u))

/-- `z` of one-hot column `p`. -/
def zch (u : List R) (p : Nat) : R := (u.take I.az).getD (I.a2 + p) zero
/-- `val_eval - init.eval(r_addr) + Σ_A z_A L_A`. -/
def claim2 (u : List R) : R :=
  add (sub (valE I P u) (mle I.init (xa I u))) (sumTo (fun p => mul (zch I u p) (oL I P u p)) (nwide I.cs))
def r2 (u : List R) : List R := seg u I.az I.τ
def wa2E (u : List R) (i : Nat) : R := P.waEvals2 (u.take I.a3) i
def incE (u : List R) : R := P.incEval2 (u.take I.a3)
def oR (u : List R) (p : Nat) : R := P.orthRho (u.take I.a3) p
def oS (u : List R) (p : Nat) : R := P.orthSig (u.take I.a3) p
def run2 (u : List R) : Option R :=
  scRunNodes node (fun pref => P.cycle (u.take I.az ++ pref)) (fun _ => max (I.cs.length + 2) 3) []
    (claim2 I P u) (r2 I u)
/-- `product(wa_evals2) · inc_eval2 · lt_points(r2, r_cycle) + eq_points(r', r2) · orth`. -/
def fin2 (u : List R) : R :=
  add (mul (mul (prodTo (wa2E I P u) I.cs.length) (incE I P u)) (ltPoints (r2 I u) (yc I u)))
    (mul (eqPoints (rp I u) (r2 I u))
      (sumTo (fun p => mul (mul (zch I u p) (oR I P u p)) (oS I P u p)) (nwide I.cs)))

def es (u : List R) : List R := seg u I.a3 4
def vals (u : List R) : List R := [we I P u 0, we I P u 1, we I P u 2, incE I P u]
def claim3 (u : List R) : R := linComb zero (vals I P u) (es I u)
def lp (u : List R) : List R := seg u I.a4 6
def laneE (u : List R) : List R := (List.range 4).map (P.laneEvals (u.take I.a5))
def run3 (u : List R) : Option R :=
  scRunNodes node (fun pref => P.lane (u.take I.a4 ++ pref)) (fun _ => 2) [] (claim3 I P u)
    (lp I u)
def fin3 (u : List R) : R := mul (laneWeight I.lw (lp I u)) (linComb zero (laneE I P u) (es I u))

abbrev Chk2 (u : List R) : Prop := run1 I P node u = some (fin1 I P u)
abbrev Chk3 (u : List R) : Prop := run2 I P node u = some (fin2 I P u)
abbrev Chk5 (u : List R) : Prop := run3 I P node u = some (fin3 I P u)

/-- **The verifier accepts.** -/
abbrev Accepts (u : List R) : Prop := Chk2 I P node u ∧ Chk3 I P node u ∧ Chk5 I P node u

/-- The digit claims at `(r_addr, r_cycle)`. -/
abbrev DigitsOk (u : List R) : Prop :=
  ∀ i, i < I.cs.length → digClaim I.cs I.C.ra I.C.RA i (xa I u) (yc I u) (raE I P u i)
    ∧ digClaim I.cs I.C.wa I.C.WA i (xa I u) (yc I u) (waE I P u i)

/-- The write digit claims at `(r_addr, r2)`. -/
abbrev Digits2Ok (u : List R) : Prop :=
  ∀ i, i < I.cs.length → digClaim I.cs I.C.wa I.C.WA i (xa I u) (r2 I u) (wa2E I P u i)

/-- The orthogonality claims at `(rho_i, r2)` and `(sigma_i, r2)`. -/
abbrev OrthOk (u : List R) : Prop :=
  ∀ p, p < nwide I.cs →
    mle (I.wTab p) (digPt I.cs (wcol I.cs p).2 (rho I u) ++ r2 I u) = oR I P u p
      ∧ mle (I.wTab p) (digPt I.cs (wcol I.cs p).2 (sigma I u) ++ r2 I u) = oS I P u p

/-- The address bit claims at `r'`. -/
abbrev LinksOk (u : List R) : Prop :=
  ∀ p, p < nwide I.cs → ∀ t, t < wd I.cs (wcol I.cs p).2 →
    mle (bitCol (I.data.addrOf p) (off I.cs (wcol I.cs p).2 + t)) (rp I u) = lk I P u p t

/-- The lane claims at `(lane, r')` and `(lane, r2)`. -/
abbrev LanesOk (u : List R) : Prop :=
  laneE I P u = [mle I.Lrv (lp I u ++ rp I u), mle I.Lwv (lp I u ++ rp I u),
    mle I.Linc (lp I u ++ rp I u), mle I.Linc (lp I u ++ r2 I u)]

/-- **Every output claim holds** on the columns' extensions. -/
abbrev ClaimsHold (u : List R) : Prop :=
  DigitsOk I P u ∧ Digits2Ok I P u ∧ OrthOk I P u ∧ LinksOk I P u ∧ LanesOk I P u

/-! ### States between stages -/

abbrev WordsOk (u : List R) : Prop :=
  we I P u 0 = mle (wordOf I.lw I.Lrv) (rp I u) ∧ we I P u 1 = mle (wordOf I.lw I.Lwv) (rp I u)
    ∧ we I P u 2 = mle I.inc (rp I u)

/-- The orthogonality values `L_A` are the true ones. -/
abbrev OrthLOk (u : List R) : Prop :=
  ∀ p, p < nwide I.cs → oL I P u p
    = mle (fun j => mul (colPt I.cs I.C p (rho I u) j) (colPt I.cs I.C p (sigma I u) j)) (rp I u)

def trues (u : List R) : List R :=
  [mle (wordOf I.lw I.Lrv) (rp I u), mle (wordOf I.lw I.Lwv) (rp I u), mle I.inc (rp I u),
    mle I.inc (r2 I u)]

/-- The lt table at `r_cycle`. -/
def ltT (u : List R) : Nat → R := fun j' => ltPoints ((bitsOf I.τ j').map bitVal) (yc I u)

abbrev G1 (u : List R) : Prop :=
  WordsOk I P u ∧ OrthLOk I P u ∧ LinksOk I P u
    ∧ claim1 I P u = cubeSum (mainTermsW I.cs (rp I u) (rho I u) (sigma I u) (batch I u) I.C I.data.vt)
        (I.cs.sum + I.τ)

abbrev G2 (u : List R) : Prop :=
  Chk2 I P node u ∧ WordsOk I P u ∧ LinksOk I P u ∧ DigitsOk I P u ∧ OrthLOk I P u
    ∧ valE I P u = mle I.data.vt (xa I u ++ yc I u)

abbrev Gz (u : List R) : Prop :=
  Chk2 I P node u ∧ WordsOk I P u ∧ LinksOk I P u ∧ DigitsOk I P u
    ∧ claim2 I P u = cubeSum (secondTerms I.cs (rp I u) (rho I u) (sigma I u) (xa I u) (zch I u) I.C
        (ltT I u) I.inc) I.τ

abbrev G3 (u : List R) : Prop :=
  Chk2 I P node u ∧ WordsOk I P u ∧ LinksOk I P u ∧ DigitsOk I P u ∧ Chk3 I P node u
    ∧ Digits2Ok I P u ∧ OrthOk I P u ∧ incE I P u = mle I.inc (r2 I u)

abbrev G4 (u : List R) : Prop :=
  Chk2 I P node u ∧ Chk3 I P node u ∧ LinksOk I P u ∧ DigitsOk I P u ∧ Digits2Ok I P u
    ∧ OrthOk I P u ∧ claim3 I P u = linComb zero (trues I u) (es I u)

abbrev G5 (u : List R) : Prop := Accepts I P node u ∧ ClaimsHold I P u

/-! ### Later challenges do not change earlier quantities -/

variable (p s : List R)

theorem rp_app (h : I.τ ≤ p.length) : rp I (p ++ s) = rp I p := take_app p s h
theorem rho_app (h : I.o1 ≤ p.length) : rho I (p ++ s) = rho I p := seg_app p s (by woffs)
theorem sigma_app (h : I.o1 ≤ p.length) : sigma I (p ++ s) = sigma I p := seg_app p s (by woffs)

theorem we_app (h : I.o1 ≤ p.length) : we I P (p ++ s) = we I P p := by
  funext c; unfold we; rw [take_app p s h]
theorem oL_app (h : I.o1 ≤ p.length) : oL I P (p ++ s) = oL I P p := by
  funext c; unfold oL; rw [take_app p s h]
theorem lk_app (h : I.o1 ≤ p.length) : lk I P (p ++ s) = lk I P p := by
  funext c t; unfold lk; rw [take_app p s h]

theorem gch_app (h : I.a1 ≤ p.length) : gch I (p ++ s) = gch I p := by
  unfold gch; rw [take_app p s h]
theorem g1_app (h : I.a1 ≤ p.length) : g1 I (p ++ s) = g1 I p := by
  funext q; unfold g1; rw [take_app p s h]
theorem g2_app (h : I.a1 ≤ p.length) : g2 I (p ++ s) = g2 I p := by
  funext q; unfold g2; rw [take_app p s h]
theorem lam_app (h : I.a1 ≤ p.length) : lam I (p ++ s) = lam I p := by
  funext q t; unfold lam; rw [take_app p s h]
theorem batch_app (h : I.a1 ≤ p.length) : batch I (p ++ s) = batch I p := by
  unfold batch; rw [gch_app I p s h, g1_app I p s h, g2_app I p s h, lam_app I p s h]

theorem wclaim_app (h : I.a1 ≤ p.length) : wclaim I P (p ++ s) = wclaim I P p := by
  unfold wclaim
  rw [g1_app I p s h, g2_app I p s h, lam_app I p s h, oL_app I P p s (by woffs),
    lk_app I P p s (by woffs)]

theorem claim1_app (h : I.a1 ≤ p.length) : claim1 I P (p ++ s) = claim1 I P p := by
  unfold claim1
  rw [we_app I P p s (by woffs), gch_app I p s h, wclaim_app I P p s h]

theorem wordsOk_app (h : I.o1 ≤ p.length) : WordsOk I P (p ++ s) = WordsOk I P p := by
  simp only [WordsOk, we_app I P p s h, rp_app I p s (by woffs)]

theorem orthLOk_app (h : I.o1 ≤ p.length) : OrthLOk I P (p ++ s) = OrthLOk I P p := by
  simp only [OrthLOk, oL_app I P p s h, rp_app I p s (by woffs), rho_app I p s h, sigma_app I p s h]

theorem linksOk_app (h : I.o1 ≤ p.length) : LinksOk I P (p ++ s) = LinksOk I P p := by
  simp only [LinksOk, lk_app I P p s h, rp_app I p s (by woffs)]

theorem xa_app (h : I.a2 ≤ p.length) : xa I (p ++ s) = xa I p := seg_app p s (by woffs)
theorem yc_app (h : I.a2 ≤ p.length) : yc I (p ++ s) = yc I p := seg_app p s (by woffs)
theorem pt1_app (h : I.a2 ≤ p.length) : pt1 I (p ++ s) = pt1 I p := seg_app p s (by woffs)

theorem raE_app (h : I.a2 ≤ p.length) : raE I P (p ++ s) = raE I P p := by
  funext b; unfold raE; rw [take_app p s h]
theorem waE_app (h : I.a2 ≤ p.length) : waE I P (p ++ s) = waE I P p := by
  funext b; unfold waE; rw [take_app p s h]
theorem valE_app (h : I.a2 ≤ p.length) : valE I P (p ++ s) = valE I P p := by
  unfold valE; rw [take_app p s h]

theorem evOf_app (h : I.a2 ≤ p.length) : evOf I P (p ++ s) = evOf I P p := by
  funext q; unfold evOf; rw [raE_app I P p s h, waE_app I P p s h]

theorem linear_app (h : I.a2 ≤ p.length) : linear I P (p ++ s) = linear I P p := by
  unfold linear
  rw [xa_app I p s h, rho_app I p s (by woffs), sigma_app I p s (by woffs), g1_app I p s (by woffs),
    g2_app I p s (by woffs), lam_app I p s (by woffs), evOf_app I P p s h]

theorem chk2_app (h : I.a2 ≤ p.length) : Chk2 I P node (p ++ s) = Chk2 I P node p := by
  have hr : run1 I P node (p ++ s) = run1 I P node p := by
    unfold run1
    rw [take_app p s (show I.a1 ≤ p.length by woffs), claim1_app I P p s (by woffs),
      pt1_app I p s h]
  have hf : fin1 I P (p ++ s) = fin1 I P p := by
    unfold fin1
    rw [rp_app I p s (by woffs), yc_app I p s h, raE_app I P p s h, waE_app I P p s h,
      gch_app I p s (by woffs), valE_app I P p s h, linear_app I P p s h]
  simp only [Chk2, hr, hf]

theorem digitsOk_app (h : I.a2 ≤ p.length) : DigitsOk I P (p ++ s) = DigitsOk I P p := by
  simp only [DigitsOk, xa_app I p s h, yc_app I p s h, raE_app I P p s h, waE_app I P p s h]

theorem zch_app (h : I.az ≤ p.length) : zch I (p ++ s) = zch I p := by
  funext q; unfold zch; rw [take_app p s h]

theorem claim2_app (h : I.az ≤ p.length) : claim2 I P (p ++ s) = claim2 I P p := by
  unfold claim2
  rw [valE_app I P p s (by woffs), xa_app I p s (by woffs), zch_app I p s h,
    oL_app I P p s (by woffs)]

theorem r2_app (h : I.a3 ≤ p.length) : r2 I (p ++ s) = r2 I p := seg_app p s (by woffs)
theorem wa2E_app (h : I.a3 ≤ p.length) : wa2E I P (p ++ s) = wa2E I P p := by
  funext b; unfold wa2E; rw [take_app p s h]
theorem incE_app (h : I.a3 ≤ p.length) : incE I P (p ++ s) = incE I P p := by
  unfold incE; rw [take_app p s h]
theorem oR_app (h : I.a3 ≤ p.length) : oR I P (p ++ s) = oR I P p := by
  funext b; unfold oR; rw [take_app p s h]
theorem oS_app (h : I.a3 ≤ p.length) : oS I P (p ++ s) = oS I P p := by
  funext b; unfold oS; rw [take_app p s h]

theorem chk3_app (h : I.a3 ≤ p.length) : Chk3 I P node (p ++ s) = Chk3 I P node p := by
  have hr : run2 I P node (p ++ s) = run2 I P node p := by
    unfold run2
    rw [take_app p s (show I.az ≤ p.length by woffs), claim2_app I P p s (by woffs),
      r2_app I p s h]
  have hf : fin2 I P (p ++ s) = fin2 I P p := by
    unfold fin2
    rw [wa2E_app I P p s h, incE_app I P p s h, r2_app I p s h, yc_app I p s (by woffs),
      rp_app I p s (by woffs), zch_app I p s (by woffs), oR_app I P p s h, oS_app I P p s h]
  simp only [Chk3, hr, hf]

theorem digits2Ok_app (h : I.a3 ≤ p.length) : Digits2Ok I P (p ++ s) = Digits2Ok I P p := by
  simp only [Digits2Ok, xa_app I p s (by woffs), r2_app I p s h, wa2E_app I P p s h]

theorem orthOk_app (h : I.a3 ≤ p.length) : OrthOk I P (p ++ s) = OrthOk I P p := by
  simp only [OrthOk, rho_app I p s (by woffs), sigma_app I p s (by woffs), r2_app I p s h,
    oR_app I P p s h, oS_app I P p s h]

theorem es_app (h : I.a4 ≤ p.length) : es I (p ++ s) = es I p := seg_app p s (by woffs)

theorem vals_app (h : I.a3 ≤ p.length) : vals I P (p ++ s) = vals I P p := by
  unfold vals; rw [we_app I P p s (by woffs), incE_app I P p s h]

theorem trues_app (h : I.a3 ≤ p.length) : trues I (p ++ s) = trues I p := by
  unfold trues; rw [rp_app I p s (by woffs), r2_app I p s h]

theorem claim3_app (h : I.a4 ≤ p.length) : claim3 I P (p ++ s) = claim3 I P p := by
  unfold claim3; rw [vals_app I P p s (by woffs), es_app I p s h]

end Verifier

/-! ## 3. The first claim minus the cube sum is the batched defect -/

section Batched

variable {R : Type} [LawfulField R] [DecidableEq R]

theorem getD_drop' {α : Type} (l : List α) (k i : Nat) (d : α) :
    (l.drop k).getD i d = l.getD (k + i) d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem getD_take' {α : Type} (l : List α) (k i : Nat) (h : i < k) (d : α) :
    (l.take k).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, h]

theorem seg_getD {α : Type} (l : List α) (o k t : Nat) (h : t < k) (d : α) :
    (seg l o k).getD t d = l.getD (o + t) d := by
  unfold seg; rw [getD_take' _ _ _ h, getD_drop']

theorem map_catL {β : Type} (f : Nat → List β) (m : β → R) : ∀ n,
    (catL (fun p => f p) n |> List.map m) = catL (fun p => (f p).map m) n
  | 0 => rfl
  | n + 1 => by
    show (catL (fun p => f p) n ++ f n).map m = catL (fun p => (f p).map m) n ++ (f n).map m
    rw [List.map_append, map_catL f m n]

theorem blkOff_two : ∀ n, blkOff (fun _ => 2) n = 2 * n
  | 0 => rfl
  | n + 1 => by show blkOff _ n + 2 = _; rw [blkOff_two n]; omega

theorem linComb_one (a₀ b : R) (gs : List R) :
    linComb a₀ [b] gs = add a₀ (mul (gs.getD 0 zero) b) := by
  cases gs with
  | nil => show a₀ = add a₀ (mul zero b); rw [LawfulCommRing.zero_mul, add_zero]
  | cons g gs => rfl

theorem linComb_pair (a b : R) (gs : List R) :
    linComb zero [a, b] gs = add (mul (gs.getD 0 zero) a) (mul (gs.getD 1 zero) b) := by
  rcases gs with _ | ⟨g, _ | ⟨h, gs⟩⟩
  · show zero = add (mul zero a) (mul zero b)
    rw [LawfulCommRing.zero_mul, LawfulCommRing.zero_mul, add_zero]
  · show add zero (mul g a) = add (mul g a) (mul zero b)
    rw [LawfulCommRing.zero_mul, add_zero, zero_add]
  · show add (add zero (mul g a)) (mul h b) = _
    rw [zero_add]; rfl

/-- The batched list `[W] ++ X ++ Y` against the scalars `g :: X-scalars ++ Y-scalars`. -/
theorem lc_shape (a₀ b : R) (X Y gs : List R) (k : Nat) (hX : X.length = k) :
    linComb a₀ ([b] ++ X ++ Y) gs
      = add (add (add a₀ (mul (gs.getD 0 zero) b)) (linComb zero X (seg gs 1 k)))
          (linComb zero Y (gs.drop (1 + k))) := by
  have hl : ([b] ++ X).length = 1 + k := by rw [List.length_append, hX]; rfl
  rw [linComb_append, hl, linComb_append, List.length_singleton,
    linComb_add (linComb (linComb a₀ [b] _) X _), linComb_add (linComb a₀ [b] _), linComb_one,
    List.take_take, getD_take' _ _ _ (by omega), List.drop_take,
    show 1 + k - 1 = k by omega]
  rfl

theorem lc_pairs (a b : Nat → R) (gs : List R) (n : Nat) :
    linComb zero (catL (fun p => [a p, b p]) n) (seg gs 1 (2 * n))
      = sumTo (fun p => add (mul (gs.getD (1 + 2 * p) zero) (a p))
          (mul (gs.getD (1 + 2 * p + 1) zero) (b p))) n := by
  rw [linComb_catL _ (fun _ => 2) (fun _ => rfl)]
  apply sumTo_congr
  intro p hp
  rw [linComb_pair, blkOff_two, seg_getD _ _ _ _ (by omega), seg_getD _ _ _ _ (by omega),
    seg_getD _ _ _ _ (by omega), seg_getD _ _ _ _ (by omega)]
  congr 3 <;> omega

theorem lc_blocks (c : Nat → Nat → R) (w : Nat → Nat) (gs : List R) (n : Nat) :
    linComb zero (catL (fun p => (List.range (w p)).map (c p)) n) gs
      = sumTo (fun p => sumTo (fun t => mul (gs.getD (blkOff w p + t) zero) (c p t)) (w p)) n := by
  rw [linComb_catL _ w (fun p => by simp)]
  apply sumTo_congr
  intro p _
  rw [linComb_range]
  exact sumTo_congr _ (fun t ht => by rw [seg_getD _ _ _ _ ht])

theorem sumTo_sub (f g : Nat → R) : ∀ n,
    sumTo (fun i => sub (f i) (g i)) n = sub (sumTo f n) (sumTo g n)
  | 0 => (LawfulCommRing.sub_self zero).symm
  | n + 1 => by
    show add (sumTo _ n) (sub (f n) (g n)) = sub (add (sumTo f n) (f n)) (add (sumTo g n) (g n))
    rw [sumTo_sub f g n, add_sub_sub_comm]

theorem alg_col (G1 G2 L S Q : R) (Λl ΛLw : R) :
    sub (add (add G1 (mul G2 L)) Λl) (add (mul G1 S) (add (mul G2 Q) ΛLw))
      = add (add (mul G1 (sub one S)) (mul G2 (sub L Q))) (sub Λl ΛLw) := by
  rw [← add_assoc (mul G1 S), ← add_sub_sub_comm, ← add_sub_sub_comm, ← mul_sub, mul_sub G1,
    mul_one]

/-- The ring identity behind `batched_eq`. -/
theorem alg_batched (w0 w1 w2 Rr Rw g : R) (n : Nat) (W : Nat → Nat) (G1 G2 L S Q : Nat → R)
    (Lam l Lw : Nat → Nat → R) :
    add (add (add (sub w0 Rr) (mul g (sub (sub w1 w2) Rw)))
        (sumTo (fun p => add (mul (G1 p) (sub one (S p))) (mul (G2 p) (sub (L p) (Q p)))) n))
      (sumTo (fun p => sumTo (fun t => mul (Lam p t) (sub (l p t) (Lw p t))) (W p)) n)
    = sub (add (add w0 (mul g (sub w1 w2)))
          (sumTo (fun p => add (add (G1 p) (mul (G2 p) (L p)))
            (sumTo (fun t => mul (Lam p t) (l p t)) (W p))) n))
        (add (add Rr (mul g Rw))
          (sumTo (fun p => add (mul (G1 p) (S p)) (add (mul (G2 p) (Q p))
            (sumTo (fun t => mul (Lam p t) (Lw p t)) (W p)))) n)) := by
  rw [← add_sub_sub_comm, ← add_sub_sub_comm, ← mul_sub, ← sumTo_sub,
    sumTo_congr _ (fun p _ => alg_col (G1 p) (G2 p) (L p) (S p) (Q p) _ _),
    sumTo_add (fun p => add (mul (G1 p) (sub one (S p))) (mul (G2 p) (sub (L p) (Q p)))) _ n,
    ← add_assoc]
  refine congrArg (add _) ?_
  apply sumTo_congr
  intro p _
  rw [← sumTo_sub]
  exact sumTo_congr _ (fun t _ => LawfulCommRing.mul_sub _ _ _)

theorem add_congr2 {a a' b b' : R} (h₁ : a = a') (h₂ : b = b') : add a b = add a' b' := by
  rw [h₁, h₂]

variable (I : WInst R) (P : WProver R)

theorem take_o1 (u : List R) :
    u.take (I.τ + (I.cs.sum + I.cs.sum)) = V.rp I u ++ (V.rho I u ++ V.sigma I u) := by
  unfold V.rp V.rho V.sigma
  rw [List.take_add]
  show u.take I.τ ++ seg u I.τ (I.cs.sum + I.cs.sum) = _
  rw [seg_split]

/-- **The first claim minus the cube sum of the first sum-check is the batched defect
combination** of `twist_wide_zero_check`, when the word, orthogonality and link values are
true. -/
theorem batched_eq (u : List R) (hu : u.length = I.a1) (hw : V.WordsOk I P u)
    (hL : V.OrthLOk I P u) (hl : V.LinksOk I P u) :
    linComb (mle (I.data.pad I.data.RD) (u.take (I.τ + (I.cs.sum + I.cs.sum))))
        (I.data.tabs.map (fun v => mle v (u.take (I.τ + (I.cs.sum + I.cs.sum)))))
        (u.drop (I.τ + (I.cs.sum + I.cs.sum)))
      = sub (V.claim1 I P u) (cubeSum (mainTermsW I.cs (V.rp I u) (V.rho I u) (V.sigma I u)
          (V.batch I u) I.C I.data.vt) (I.cs.sum + I.τ)) := by
  have hrpl : (V.rp I u).length = I.τ := by
    unfold V.rp; rw [List.length_take]; woffs
  have hrho : (V.rho I u).length = I.cs.sum := seg_length _ _ _ (by woffs)
  have hsig : (V.sigma I u).length = I.cs.sum := seg_length _ _ _ (by woffs)
  have hpad : ∀ f, mle (I.data.pad f) (u.take (I.τ + (I.cs.sum + I.cs.sum))) = mle f (V.rp I u) := by
    intro f
    rw [take_o1]
    have := mle_padHigh f (V.rp I u) (V.rho I u ++ V.sigma I u)
    rw [hrpl] at this
    exact this
  have hO : ∀ p, mle (oTab I.data.cs I.data.τ (I.data.col p) (I.data.T p))
        (u.take (I.τ + (I.cs.sum + I.cs.sum)))
      = sub (mle (fun j => mul (colPt I.cs I.C p (V.rho I u) j) (colPt I.cs I.C p (V.sigma I u) j))
            (V.rp I u))
          (mle (qW I.cs (wcol I.cs p).2 (colT I.cs I.C p) (digPt I.cs (wcol I.cs p).2 (V.rho I u))
            (digPt I.cs (wcol I.cs p).2 (V.sigma I u))) (V.rp I u)) := by
    intro p
    rw [take_o1]
    have := mle_oTab I.cs (wcol I.cs p).2 (colT I.cs I.C p) (V.rp I u) (V.rho I u) (V.sigma I u)
      hrho hsig
    rw [hrpl, mle_sub] at this
    exact this
  have hlinks : I.data.links = blkOff (fun q => wd I.cs (wcol I.cs q).2) (nwide I.cs) := rfl
  -- the scalars
  have hgs : ∀ i, i < 1 + 2 * nwide I.cs + I.data.links →
      (u.drop (I.τ + (I.cs.sum + I.cs.sum))).getD i zero = (u.take I.a1).getD (I.o1 + i) zero := by
    intro i hi
    rw [getD_drop', getD_take' _ _ _ (by woffs)]
    rfl
  unfold WData.tabs
  rw [List.map_append, List.map_append, List.map_singleton, map_catL, map_catL]
  simp only [List.map_cons, List.map_nil, List.map_map]
  have hnw : I.data.nw = nwide I.cs := rfl
  rw [lc_shape _ _ _ _ _ (2 * nwide I.cs) (by
      rw [catL_length _ (fun _ => 2) (fun _ => rfl), blkOff_two]; rfl), hnw, lc_pairs, lc_blocks]
  rw [mainTermsW_cubeSum I.cs I.τ (V.rp I u) hrpl, mle_add, mle_scale]
  obtain ⟨hw0, hw1, hw2⟩ := hw
  unfold V.claim1
  rw [hw0, hw1, hw2]
  refine Eq.trans ?_ (alg_batched (mle (wordOf I.lw I.Lrv) (V.rp I u)) (mle (wordOf I.lw I.Lwv) (V.rp I u))
    (mle I.inc (V.rp I u)) (mle (rSum I.cs I.C.ra I.C.RA I.data.vt) (V.rp I u))
    (mle (rSum I.cs I.C.wa I.C.WA I.data.vt) (V.rp I u)) (V.gch I u) (nwide I.cs)
    (fun p => wd I.cs (wcol I.cs p).2) (V.g1 I u) (V.g2 I u) (V.oL I P u)
    (fun p => mle (sW I.cs (wcol I.cs p).2 (colT I.cs I.C p)) (V.rp I u))
    (fun p => mle (qW I.cs (wcol I.cs p).2 (colT I.cs I.C p) (digPt I.cs (wcol I.cs p).2 (V.rho I u))
      (digPt I.cs (wcol I.cs p).2 (V.sigma I u))) (V.rp I u))
    (V.lam I u) (V.lk I P u) (fun p t => mle (lW I.cs (wcol I.cs p).2 (colT I.cs I.C p) t) (V.rp I u)))
  refine add_congr2 (add_congr2 (add_congr2 ?_ ?_) ?_) ?_
  · rw [hpad]
    exact mle_sub _ _ _
  · rw [hgs 0 (by omega), hpad, Nat.add_zero]
    congr 1
    show mle (fun j => sub (sub (wordOf I.lw I.Lwv j) (I.inc j)) (rSum I.cs I.C.wa I.C.WA I.data.vt j))
      (V.rp I u) = _
    rw [mle_sub, mle_sub]
  · apply sumTo_congr
    intro p hp
    rw [hgs _ (by omega), hgs _ (by omega), hO, ← hL p hp, hpad]
    unfold WData.SD
    rw [mle_sub (fun _ => one), mle_const, show I.o1 + (1 + 2 * p) = I.o1 + 1 + 2 * p by omega,
      show I.o1 + (1 + 2 * p + 1) = I.o1 + 1 + 2 * p + 1 by omega]
    rfl
  · apply sumTo_congr
    intro p hp
    apply sumTo_congr
    intro t ht
    have hb : blkOff (fun p => wd I.data.cs (I.data.col p)) p
        = blkOff (fun q => wd I.cs (wcol I.cs q).2) p := rfl
    have hend := blkOff_end_le (fun q => wd I.cs (wcol I.cs q).2) p (nwide I.cs) hp
    have ht' : t < wd I.cs (wcol I.cs p).2 := ht
    show mul _ (mle (I.data.pad (I.data.LD p t)) _) = _
    rw [getD_drop', getD_drop', hpad, hb]
    unfold V.lam
    rw [getD_take' _ _ _ (by rw [← hlinks] at hend; woffs)]
    congr 1
    · congr 1
      woffs
    · rw [← hl p hp t ht']
      exact mle_sub _ _ _


/-- Re-evaluate the public orthogonality columns at the three points
drawn from this transcript. Word and link openings are separate. -/
def checkOrthL (u : List R) : Bool :=
  (List.range (nwide I.cs)).all fun p =>
    decide (oL I P u p =
      mle (fun j => mul (colPt I.cs I.C p (rho I u) j) (colPt I.cs I.C p (sigma I u) j)) (rp I u))

theorem orthL_of_check (u : List R) (h : checkOrthL I P u = true) : OrthLOk I P u := by
  simpa only [checkOrthL, List.all_eq_true, List.mem_range, decide_eq_true_eq, OrthLOk] using h

theorem batched_eq_of_check (u : List R) (hu : u.length = I.a1) (hw : V.WordsOk I P u)
    (hL : checkOrthL I P u = true) (hl : V.LinksOk I P u) :
    linComb (mle (I.data.pad I.data.RD) (u.take (I.τ + (I.cs.sum + I.cs.sum))))
        (I.data.tabs.map (fun v => mle v (u.take (I.τ + (I.cs.sum + I.cs.sum)))))
        (u.drop (I.τ + (I.cs.sum + I.cs.sum)))
      = sub (V.claim1 I P u) (cubeSum (mainTermsW I.cs (V.rp I u) (V.rho I u) (V.sigma I u)
          (V.batch I u) I.C I.data.vt) (I.cs.sum + I.τ)) :=
  batched_eq I P u hu hw (orthL_of_check I P u hL) hl

end Batched

end V

end Wide

end Dsig.Piop.Twist
