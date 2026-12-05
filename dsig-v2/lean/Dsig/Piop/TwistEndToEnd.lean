/-
# `Dsig.Piop.TwistEndToEnd` — soundness of the Twist verifier with one-bit digits

The configuration of the semantic zkVM: every digit one bit wide (`d = kappa`, no one-hot
column, so no `rho`/`sigma` dependence and no (S), (O) or link terms).

**Columns** (`TwistInst`): addresses `ra`, `wa : Nat → Nat` whose bits are the committed address
bit columns (`bitCol`), lane-bit tables `Lrv`, `Lwv`, `Linc` on `lw.length + tau` variables
(lane low), whose word values are `wordOf lw L j = Σ_u laneVal lw u · L(u + 2^|lw| j)`, and a
public initial memory `init`.

**Prover** (`TwistProver`): every message is an arbitrary function of the challenges drawn
before it.

**Verifier** (`OneBit.Accepts`): `verify_mode` with `Mode::SOUND` for `wide = 0`, step by step.
The challenge tuple is `r' (tau) · rho, sigma (2 kappa) · g · main rounds (kappa + tau) ·
cycle rounds (tau) · e (4) · lane rounds (6)`; the round messages are values at nodes
(`scRunNodes`).  `ClaimsHold` is the list `assemble_claims` returns, each holding on the
columns' extensions.

`twist_one_bit_sound`: if the trace given by the columns is not consistent, the tuples on which
the verifier accepts and every output claim holds are at most
`twistErrorNumerator kappa tau kappa 0 0 / |S|` of all tuples.

Forms are the general-characteristic ones: `eq(a, b) = ab + (1-a)(1-b)`, the write claim
`wv - inc`, the cycle claim `val_eval - init_eval`, the digit claim `eq(x, a~(y)) = value`.  The
Rust uses their characteristic-2 forms `1 + a + b`, `wv + inc`, `val_eval + init_eval` and
`a~(y) = value + 1 + x`; the identification of the two is not part of this file.
-/
import Dsig.Piop.TwistOneBit

namespace Dsig.Piop.Twist

set_option autoImplicit false
set_option linter.unusedSectionVars false

open CommRingOps LawfulCommRing

/-! ## 1. Segments of a challenge tuple -/

section Lists

variable {α : Type}

/-- The `k` challenges after the first `m`. -/
def seg (u : List α) (m k : Nat) : List α := (u.drop m).take k

theorem take_app (p s : List α) {m : Nat} (h : m ≤ p.length) : (p ++ s).take m = p.take m :=
  List.take_append_of_le_length h

theorem seg_app (p s : List α) {m k : Nat} (h : m + k ≤ p.length) :
    seg (p ++ s) m k = seg p m k := by
  unfold seg
  rw [List.drop_append_of_le_length (by omega),
    List.take_append_of_le_length (by rw [List.length_drop]; omega)]

theorem seg_right (p s : List α) {m k : Nat} (hp : p.length = m) (hs : s.length = k) :
    seg (p ++ s) m k = s := by
  unfold seg
  rw [List.drop_left' hp, List.take_of_length_le (by omega)]

theorem seg_split (u : List α) (m k₁ k₂ : Nat) :
    seg u m (k₁ + k₂) = seg u m k₁ ++ seg u (m + k₁) k₂ := by
  unfold seg
  rw [List.take_add, List.drop_drop]

theorem seg_length (u : List α) (m k : Nat) (h : m + k ≤ u.length) : (seg u m k).length = k := by
  unfold seg
  rw [List.length_take, List.length_drop]
  omega

theorem getD_app (p s : List α) (d : α) {i : Nat} (h : i < p.length) :
    (p ++ s).getD i d = p.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_last (p : List α) (g d : α) : (p ++ [g]).getD p.length d = g := by
  simp [List.getD_eq_getElem?_getD]

theorem tuples_one_filter (S : List α) (q : List α → Bool) :
    ((tuples S 1).filter q).length = (S.filter (fun g => q [g])).length := by
  show ((S.flatMap (fun r => [[r]])).filter q).length = _
  induction S with
  | nil => rfl
  | cons a S ih =>
    rw [List.flatMap_cons, List.filter_append, List.length_append, ih]
    cases h : q [a] <;> simp [h] <;> omega

end Lists

theorem nodesDistinct_mono {F : Type} [LawfulField F] (node : Nat → F) {m n : Nat} (hmn : m ≤ n)
    (h : NodesDistinct node n) : NodesDistinct node m :=
  fun i j hi hj e => h i j (by omega) (by omega) e

/-! ## 2. Columns, prover, lanes -/

/-- The committed columns of a one-bit-digit Twist instance and the public data. -/
structure TwistInst (R : Type) where
  κ : Nat
  τ : Nat
  init : Nat → R
  ra : Nat → Nat
  wa : Nat → Nat
  lw : List R
  Lrv : Nat → R
  Lwv : Nat → R
  Linc : Nat → R

/-- A prover strategy: each message as a function of the challenges drawn before it. -/
structure TwistProver (R : Type) where
  wordEvals : List R → Nat → R
  main : List R → List R
  raEvals : List R → Nat → R
  waEvals : List R → Nat → R
  valEval : List R → R
  cycle : List R → List R
  waEvals2 : List R → Nat → R
  incEval2 : List R → R
  lane : List R → List R
  laneEvals : List R → Nat → R

section Lanes

variable {R : Type} [LawfulCommRing R]

/-- The word of cycle `j` from its lane-bit table: `Σ_u laneVal(u) · L(u + 2^|lw| j)`. -/
def wordOf (lw : List R) (L : Nat → R) (j : Nat) : R :=
  sumTo (fun u => mul (laneVal lw u) (L (u + 2 ^ lw.length * j))) (2 ^ lw.length)

/-- The lane-bit table with the cycle bound to `y`. -/
def laneFold (lw : List R) (L : Nat → R) (y : List R) : Nat → R :=
  fun u => mle (fun j => L (u + 2 ^ lw.length * j)) y

theorem mle_laneFold (lw : List R) (L : Nat → R) (y s : List R) (hs : s.length = lw.length) :
    mle (laneFold lw L y) s = mle L (s ++ y) := by
  unfold laneFold
  rw [mle_append, hs]
  exact mle_swap (fun lo hi => L (lo + 2 ^ lw.length * hi)) s y

theorem sum_laneFold (lw : List R) (L : Nat → R) (y : List R) :
    sumTo (fun u => mul (laneVal lw u) (laneFold lw L y u)) (2 ^ lw.length)
      = mle (wordOf lw L) y := by
  unfold wordOf laneFold
  rw [mle_sumTo (fun u j => mul (laneVal lw u) (L (u + 2 ^ lw.length * j))) y]
  exact sumTo_congr _ (fun u _ => (mle_scale _ _ _).symm)

theorem sumTo_dot (lv : Nat → R) (N : Nat) : ∀ (es : List R) (Ls : List (Nat → R)),
    sumTo (fun u => mul (lv u) (dotList es (Ls.map (fun L => L u)))) N
      = dotList es (Ls.map (fun L => sumTo (fun u => mul (lv u) (L u)) N))
  | [], _ => sumTo_eq_zero N (fun _ _ => LawfulCommRing.mul_zero _)
  | _ :: _, [] => sumTo_eq_zero N (fun _ _ => LawfulCommRing.mul_zero _)
  | e :: es, L :: Ls => by
    show sumTo (fun u => mul (lv u) (add (mul e (L u)) (dotList es (Ls.map (fun L => L u))))) N
      = add (mul e (sumTo (fun u => mul (lv u) (L u)) N))
          (dotList es (Ls.map (fun L => sumTo (fun u => mul (lv u) (L u)) N)))
    rw [← sumTo_dot lv N es Ls, ← sumTo_mul_left, ← sumTo_add]
    apply sumTo_congr
    intro u _
    rw [left_distrib, mul_left_comm' (lv u) e]

end Lanes

namespace TwistInst

variable {R : Type} [LawfulCommRing R] (I : TwistInst R)

/-- Challenges before `g`: `r'`, `rho`, `sigma`. -/
def o1 : Nat := I.τ + 2 * I.κ
/-- End of the batching scalar `g`. -/
def a1 : Nat := I.o1 + 1
/-- End of the first sum-check. -/
def a2 : Nat := I.a1 + (I.κ + I.τ)
/-- End of the second sum-check. -/
def a3 : Nat := I.a2 + I.τ
/-- End of the lane scalars. -/
def a4 : Nat := I.a3 + 4
/-- End of the lane sum-check: all challenges. -/
def a5 : Nat := I.a4 + 6

/-- The trace the columns describe. -/
def trace : Nat → Cycle R := fun j => ⟨I.ra j, wordOf I.lw I.Lrv j, I.wa j, wordOf I.lw I.Lwv j⟩

/-- The increment column. -/
def inc : Nat → R := wordOf I.lw I.Linc

/-- The `Val` table on `kappa + tau` variables. -/
def vt : Nat → R := valTab I.κ I.init I.trace I.inc

end TwistInst

macro "offs" : tactic => `(tactic| ((try simp only [TwistInst.o1, TwistInst.a1, TwistInst.a2,
  TwistInst.a3, TwistInst.a4, TwistInst.a5] at *) <;> omega))

/-! ## 3. The verifier -/

namespace OneBit

section Verifier

variable {R : Type} [LawfulField R] [DecidableEq R]
variable (I : TwistInst R) (P : TwistProver R) (node : Nat → R)

def rp (u : List R) : List R := u.take I.τ
def gch (u : List R) : R := u.getD I.o1 zero
def we (u : List R) (c : Nat) : R := P.wordEvals (u.take I.o1) c
/-- `read · word_evals[0] + write · (word_evals[1] - word_evals[2])`, read = 1, write = g. -/
def claim1 (u : List R) : R := add (we I P u 0) (mul (gch I u) (sub (we I P u 1) (we I P u 2)))

def xa (u : List R) : List R := seg u I.a1 I.κ
def yc (u : List R) : List R := seg u (I.a1 + I.κ) I.τ
def pt1 (u : List R) : List R := seg u I.a1 (I.κ + I.τ)
def raE (u : List R) (b : Nat) : R := P.raEvals (u.take I.a2) b
def waE (u : List R) (b : Nat) : R := P.waEvals (u.take I.a2) b
def valE (u : List R) : R := P.valEval (u.take I.a2)
def run1 (u : List R) : Option R :=
  scRunNodes node (fun pref => P.main (u.take I.a1 ++ pref)) (mainDeg I.κ) [] (claim1 I P u)
    (pt1 I u)
/-- `eq_points(r', r_cycle) · (rw · val_eval + linear)` with `linear = 0` (no one-hot column). -/
def fin1 (u : List R) : R :=
  mul (eqPoints (rp I u) (yc I u))
    (mul (add (prodTo (raE I P u) I.κ) (mul (gch I u) (prodTo (waE I P u) I.κ))) (valE I P u))

/-- `val_eval - init.eval(r_addr)`, with `init.eval` the extension of the initial memory. -/
def claim2 (u : List R) : R := sub (valE I P u) (mle I.init (xa I u))
def r2 (u : List R) : List R := seg u I.a2 I.τ
def wa2E (u : List R) (b : Nat) : R := P.waEvals2 (u.take I.a3) b
def incE (u : List R) : R := P.incEval2 (u.take I.a3)
def run2 (u : List R) : Option R :=
  scRunNodes node (fun pref => P.cycle (u.take I.a2 ++ pref)) (fun _ => I.κ + 2) []
    (claim2 I P u) (r2 I u)
/-- `product(wa_evals2) · inc_eval2 · lt_points(r2, r_cycle)` (the orthogonality term is 0). -/
def fin2 (u : List R) : R :=
  mul (mul (prodTo (wa2E I P u) I.κ) (incE I P u)) (ltPoints (r2 I u) (yc I u))

def es (u : List R) : List R := seg u I.a3 4
def vals (u : List R) : List R := [we I P u 0, we I P u 1, we I P u 2, incE I P u]
def claim3 (u : List R) : R := linComb zero (vals I P u) (es I u)
def lp (u : List R) : List R := seg u I.a4 6
def laneE (u : List R) : List R := (List.range 4).map (P.laneEvals (u.take I.a5))
def run3 (u : List R) : Option R :=
  scRunNodes node (fun pref => P.lane (u.take I.a4 ++ pref)) (fun _ => 2) [] (claim3 I P u)
    (lp I u)
def fin3 (u : List R) : R := mul (laneWeight I.lw (lp I u)) (linComb zero (laneE I P u) (es I u))

/-- The first sum-check: round checks and the final check. -/
abbrev Chk2 (u : List R) : Prop := run1 I P node u = some (fin1 I P u)
/-- The second sum-check. -/
abbrev Chk3 (u : List R) : Prop := run2 I P node u = some (fin2 I P u)
/-- The lane sum-check. -/
abbrev Chk5 (u : List R) : Prop := run3 I P node u = some (fin3 I P u)

/-- **The verifier accepts.** -/
abbrev Accepts (u : List R) : Prop := Chk2 I P node u ∧ Chk3 I P node u ∧ Chk5 I P node u

/-- The digit claims at `(r_addr, r_cycle)`. -/
abbrev DigitsOk (u : List R) : Prop :=
  ∀ b, b < I.κ → eqBit ((xa I u).getD b zero) (mle (bitCol I.ra b) (yc I u)) = raE I P u b
    ∧ eqBit ((xa I u).getD b zero) (mle (bitCol I.wa b) (yc I u)) = waE I P u b

/-- The write digit claims at `(r_addr, r2)`. -/
abbrev Digits2Ok (u : List R) : Prop :=
  ∀ b, b < I.κ → eqBit ((xa I u).getD b zero) (mle (bitCol I.wa b) (r2 I u)) = wa2E I P u b

/-- The lane claims at `(lane, r')` and `(lane, r2)`. -/
abbrev LanesOk (u : List R) : Prop :=
  laneE I P u = [mle I.Lrv (lp I u ++ rp I u), mle I.Lwv (lp I u ++ rp I u),
    mle I.Linc (lp I u ++ rp I u), mle I.Linc (lp I u ++ r2 I u)]

/-- **Every output claim holds** on the columns' extensions. -/
abbrev ClaimsHold (u : List R) : Prop := DigitsOk I P u ∧ Digits2Ok I P u ∧ LanesOk I P u

/-! ### States between stages: every outstanding claim is true -/

abbrev WordsOk (u : List R) : Prop :=
  we I P u 0 = mle (wordOf I.lw I.Lrv) (rp I u) ∧ we I P u 1 = mle (wordOf I.lw I.Lwv) (rp I u)
    ∧ we I P u 2 = mle I.inc (rp I u)

def trues (u : List R) : List R :=
  [mle (wordOf I.lw I.Lrv) (rp I u), mle (wordOf I.lw I.Lwv) (rp I u), mle I.inc (rp I u),
    mle I.inc (r2 I u)]

abbrev G1 (u : List R) : Prop :=
  WordsOk I P u ∧ claim1 I P u = cubeSum (mainTerms I.κ (rp I u) (gch I u) I.ra I.wa I.vt) (I.κ + I.τ)

abbrev G2 (u : List R) : Prop :=
  Chk2 I P node u ∧ WordsOk I P u ∧ DigitsOk I P u ∧ valE I P u = mle I.vt (xa I u ++ yc I u)

abbrev G3 (u : List R) : Prop :=
  Chk2 I P node u ∧ WordsOk I P u ∧ DigitsOk I P u ∧ Chk3 I P node u ∧ Digits2Ok I P u
    ∧ incE I P u = mle I.inc (r2 I u)

abbrev G4 (u : List R) : Prop :=
  Chk2 I P node u ∧ Chk3 I P node u ∧ DigitsOk I P u ∧ Digits2Ok I P u
    ∧ claim3 I P u = linComb zero (trues I u) (es I u)

abbrev G5 (u : List R) : Prop := Accepts I P node u ∧ ClaimsHold I P u

/-! ### Later challenges do not change earlier quantities -/

variable (p s : List R)

theorem rp_app (h : I.τ ≤ p.length) : rp I (p ++ s) = rp I p := take_app p s h

theorem we_app (h : I.o1 ≤ p.length) : we I P (p ++ s) = we I P p := by
  funext c
  unfold we
  rw [take_app p s h]

theorem gch_app (h : I.o1 < p.length) : gch I (p ++ s) = gch I p := getD_app p s zero h

theorem claim1_app (h : I.a1 ≤ p.length) : claim1 I P (p ++ s) = claim1 I P p := by
  unfold claim1
  rw [we_app I P p s (by offs), gch_app I p s (by offs)]

theorem wordsOk_app (h : I.o1 ≤ p.length) : WordsOk I P (p ++ s) = WordsOk I P p := by
  simp only [WordsOk, we_app I P p s h, rp_app I p s (by offs)]

theorem xa_app (h : I.a2 ≤ p.length) : xa I (p ++ s) = xa I p := seg_app p s (by offs)
theorem yc_app (h : I.a2 ≤ p.length) : yc I (p ++ s) = yc I p := seg_app p s (by offs)
theorem pt1_app (h : I.a2 ≤ p.length) : pt1 I (p ++ s) = pt1 I p := seg_app p s (by offs)

theorem raE_app (h : I.a2 ≤ p.length) : raE I P (p ++ s) = raE I P p := by
  funext b
  unfold raE
  rw [take_app p s h]

theorem waE_app (h : I.a2 ≤ p.length) : waE I P (p ++ s) = waE I P p := by
  funext b
  unfold waE
  rw [take_app p s h]

theorem valE_app (h : I.a2 ≤ p.length) : valE I P (p ++ s) = valE I P p := by
  unfold valE
  rw [take_app p s h]

theorem chk2_app (h : I.a2 ≤ p.length) : Chk2 I P node (p ++ s) = Chk2 I P node p := by
  have hr : run1 I P node (p ++ s) = run1 I P node p := by
    unfold run1
    rw [take_app p s (show I.a1 ≤ p.length by offs), claim1_app I P p s (by offs),
      pt1_app I p s h]
  have hf : fin1 I P (p ++ s) = fin1 I P p := by
    unfold fin1
    rw [rp_app I p s (by offs), yc_app I p s h, raE_app I P p s h, waE_app I P p s h,
      gch_app I p s (by offs), valE_app I P p s h]
  simp only [Chk2, hr, hf]

theorem digitsOk_app (h : I.a2 ≤ p.length) : DigitsOk I P (p ++ s) = DigitsOk I P p := by
  simp only [DigitsOk, xa_app I p s h, yc_app I p s h, raE_app I P p s h, waE_app I P p s h]

theorem r2_app (h : I.a3 ≤ p.length) : r2 I (p ++ s) = r2 I p := seg_app p s (by offs)

theorem wa2E_app (h : I.a3 ≤ p.length) : wa2E I P (p ++ s) = wa2E I P p := by
  funext b
  unfold wa2E
  rw [take_app p s h]

theorem incE_app (h : I.a3 ≤ p.length) : incE I P (p ++ s) = incE I P p := by
  unfold incE
  rw [take_app p s h]

theorem claim2_app (h : I.a2 ≤ p.length) : claim2 I P (p ++ s) = claim2 I P p := by
  unfold claim2
  rw [valE_app I P p s h, xa_app I p s h]

theorem chk3_app (h : I.a3 ≤ p.length) : Chk3 I P node (p ++ s) = Chk3 I P node p := by
  have hr : run2 I P node (p ++ s) = run2 I P node p := by
    unfold run2
    rw [take_app p s (show I.a2 ≤ p.length by offs), claim2_app I P p s (by offs),
      r2_app I p s h]
  have hf : fin2 I P (p ++ s) = fin2 I P p := by
    unfold fin2
    rw [wa2E_app I P p s h, incE_app I P p s h, r2_app I p s h, yc_app I p s (by offs)]
  simp only [Chk3, hr, hf]

theorem digits2Ok_app (h : I.a3 ≤ p.length) : Digits2Ok I P (p ++ s) = Digits2Ok I P p := by
  simp only [Digits2Ok, xa_app I p s (by offs), r2_app I p s h, wa2E_app I P p s h]

theorem es_app (h : I.a4 ≤ p.length) : es I (p ++ s) = es I p := seg_app p s (by offs)

theorem vals_app (h : I.a3 ≤ p.length) : vals I P (p ++ s) = vals I P p := by
  unfold vals
  rw [we_app I P p s (by offs), incE_app I P p s h]

theorem trues_app (h : I.a3 ≤ p.length) : trues I (p ++ s) = trues I p := by
  unfold trues
  rw [rp_app I p s (by offs), r2_app I p s h]

theorem claim3_app (h : I.a4 ≤ p.length) : claim3 I P (p ++ s) = claim3 I P p := by
  unfold claim3
  rw [vals_app I P p s (by offs), es_app I p s h]

end Verifier

/-! ## 4. The stages -/

section Stages

variable {R : Type} [LawfulField R] [DecidableEq R]
variable (I : TwistInst R) (P : TwistProver R) (node : Nat → R)

theorem stage1_alg (W₀ W₁ W₂ A B g : R) (h : add W₀ (mul g (sub W₁ W₂)) = add A (mul g B)) :
    add (sub W₀ A) (mul g (sub W₁ (add W₂ B))) = zero := by
  have e : sub W₁ (add W₂ B) = sub (sub W₁ W₂) B := by
    rw [sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg, neg_add, add_assoc]
  rw [e, LawfulCommRing.mul_sub, add_sub_sub_comm, h, LawfulCommRing.sub_self]

/-- **Stage 1** (`r'`, `rho`, `sigma`, `g`): from an inconsistent trace, the word claims and the
first sum-check's claim are all true on at most `(tau + 1) / |S|` of the tuples. -/
theorem stage1 (S : List R) (hS : S.Nodup)
    (hra : ∀ j, j < 2 ^ I.τ → I.ra j < 2 ^ I.κ) (hwa : ∀ j, j < 2 ^ I.τ → I.wa j < 2 ^ I.κ)
    (hbad : ¬ (TrueInc I.init I.trace I.inc (2 ^ I.τ) ∧ Consistent I.init I.trace (2 ^ I.τ))) :
    ((tuples S I.a1).filter (fun u => decide (G1 I P u))).length * S.length
      ≤ (I.τ + 0 + 1) * S.length ^ I.a1 := by
  have hne : ∃ v : Nat → R, (v = readDefect I.init I.trace I.inc ∨ v = writeDefect I.init I.trace I.inc)
      ∧ ∃ x, x < 2 ^ I.τ ∧ v x ≠ zero := by
    apply Classical.byContradiction
    intro hno
    apply hbad
    rw [← twist_identities_iff]
    constructor
    · intro j hj
      apply Decidable.byContradiction
      intro h
      exact hno ⟨_, Or.inl rfl, j, hj, fun hz => h (LawfulCommRing.eq_of_sub_eq_zero hz)⟩
    · intro j hj
      apply Decidable.byContradiction
      intro h
      exact hno ⟨_, Or.inr rfl, j, hj, fun hz => h (LawfulCommRing.eq_of_sub_eq_zero hz)⟩
  let RD := readDefect I.init I.trace I.inc
  let WD := writeDefect I.init I.trace I.inc
  let Az : List R → Bool := fun r => decide (mle RD r = zero ∧ mle WD r = zero)
  have hA : ((tuples S I.τ).filter Az).length * S.length ≤ I.τ * S.length ^ I.τ := by
    obtain ⟨v, hv, x, hx, hvx⟩ := hne
    refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _
      (fun r => decide (mle v r = zero)) ?_)) (mle_zero_count S hS v I.τ ⟨x, hx, hvx⟩)
    intro r _ hr
    have := of_decide_eq_true hr
    rcases hv with rfl | rfl
    · exact decide_eq_true this.1
    · exact decide_eq_true this.2
  have hB := count_compose S I.τ (2 * I.κ) I.τ 0 Az (fun u => Az (u.take I.τ)) hA
    (fun p hp hAp => by
      have hpl := tuples_length S _ p hp
      have : (tuples S (2 * I.κ)).filter (fun s => Az ((p ++ s).take I.τ)) = [] :=
        List.filter_eq_nil_iff.mpr (fun s _ => by rw [List.take_left' hpl, hAp]; decide)
      rw [this]
      simp)
  let Cz : List R → Bool := fun u => decide
    (add (mle RD (u.take I.τ)) (mul (u.getD I.o1 zero) (mle WD (u.take I.τ))) = zero)
  have hC := count_compose S I.o1 1 (I.τ + 0) 1 (fun u => Az (u.take I.τ)) Cz hB
    (fun p hp hBp => by
      have hpl : p.length = I.o1 := tuples_length S _ p hp
      rw [tuples_one_filter]
      have hdead : linLive (mle RD (p.take I.τ)) [mle WD (p.take I.τ)] [] = false := by
        have hn := of_decide_eq_false hBp
        show (decide (mle RD (p.take I.τ) = zero)
          && (decide (mle WD (p.take I.τ) = zero) && true)) = false
        rw [Bool.and_true]
        cases h : (decide (mle RD (p.take I.τ) = zero) && decide (mle WD (p.take I.τ) = zero))
        · rfl
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact absurd h hn
      have hflip := linLive_flip S hS [mle WD (p.take I.τ)] [] (mle RD (p.take I.τ)) (by simp)
        hdead
      have hcongr : S.filter (fun g => Cz (p ++ [g]))
          = S.filter (fun g => linLive (mle RD (p.take I.τ)) [mle WD (p.take I.τ)] ([] ++ [g])) :=
        List.filter_congr (fun g _ => by
          show decide (add (mle RD ((p ++ [g]).take I.τ))
              (mul ((p ++ [g]).getD I.o1 zero) (mle WD ((p ++ [g]).take I.τ))) = zero) = _
          rw [take_app p [g] (by offs), ← hpl, getD_last]
          show _ = (decide (add (mle RD (p.take I.τ)) (mul g (mle WD (p.take I.τ))) = zero)
            && true)
          rw [Bool.and_true])
      rw [hcongr]
      have := Nat.mul_le_mul_right S.length hflip
      simpa only [Nat.one_mul, Nat.pow_one] using this)
  refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ Cz ?_)) hC
  intro u hu hG
  obtain ⟨⟨hw0, hw1, hw2⟩, hc⟩ := of_decide_eq_true hG
  have hul : u.length = I.a1 := tuples_length S _ u hu
  have hrpl : (rp I u).length = I.τ := by
    unfold rp
    rw [List.length_take]
    offs
  rw [mainTerms_cubeSum I.κ I.τ (rp I u) hrpl (gch I u) I.ra I.wa hra hwa I.vt] at hc
  have hval : mle (fun hi => add (I.vt (I.ra hi + 2 ^ I.κ * hi))
        (mul (gch I u) (I.vt (I.wa hi + 2 ^ I.κ * hi)))) (rp I u)
      = add (mle (fun hi => val I.init I.trace I.inc (I.ra hi) hi) (rp I u))
          (mul (gch I u) (mle (fun hi => val I.init I.trace I.inc (I.wa hi) hi) (rp I u))) := by
    rw [← mle_scale, ← mle_add]
    apply mle_congr
    intro hi hhi
    rw [hrpl] at hhi
    show add (val I.init I.trace I.inc ((I.ra hi + 2 ^ I.κ * hi) % 2 ^ I.κ)
        ((I.ra hi + 2 ^ I.κ * hi) / 2 ^ I.κ))
      (mul (gch I u) (val I.init I.trace I.inc ((I.wa hi + 2 ^ I.κ * hi) % 2 ^ I.κ)
        ((I.wa hi + 2 ^ I.κ * hi) / 2 ^ I.κ))) = _
    rw [mod_low _ _ _ (hra hi hhi), div_low _ _ _ (hra hi hhi), mod_low _ _ _ (hwa hi hhi),
      div_low _ _ _ (hwa hi hhi)]
  rw [hval] at hc
  apply decide_eq_true
  have hRD : mle RD (u.take I.τ) = sub (mle (wordOf I.lw I.Lrv) (rp I u))
      (mle (fun hi => val I.init I.trace I.inc (I.ra hi) hi) (rp I u)) :=
    mle_sub (wordOf I.lw I.Lrv) (fun hi => val I.init I.trace I.inc (I.ra hi) hi) (rp I u)
  have hWD : mle WD (u.take I.τ) = sub (mle (wordOf I.lw I.Lwv) (rp I u))
      (add (mle I.inc (rp I u)) (mle (fun hi => val I.init I.trace I.inc (I.wa hi) hi) (rp I u))) := by
    rw [← mle_add]
    exact mle_sub (wordOf I.lw I.Lwv)
      (fun hi => add (I.inc hi) (val I.init I.trace I.inc (I.wa hi) hi)) (rp I u)
  show add (mle RD (u.take I.τ)) (mul (u.getD I.o1 zero) (mle WD (u.take I.τ))) = zero
  rw [hRD, hWD]
  unfold claim1 at hc
  rw [hw0, hw1, hw2] at hc
  exact stage1_alg _ _ _ _ _ _ hc

theorem degSum_mainDeg (κ τ : Nat) : degSum (mainDeg κ) 0 (κ + τ) = κ * 2 + τ * (κ + 2) := by
  rw [degSum_add, degSum_const _ 2 κ 0 (fun i hi => by unfold mainDeg; rw [ite_eq_left (by omega)]),
    degSum_const _ (κ + 2) τ (0 + κ) (fun i hi => by unfold mainDeg; rw [ite_eq_right (by omega)])]

/-- **Stage 2**: the first sum-check. -/
theorem stage2 (S : List R) (hS : S.Nodup) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node (I.κ + 3)) (p : List R) (hp : p ∈ tuples S I.a1)
    (hG : decide (G1 I P p) = false) :
    ((tuples S (I.κ + I.τ)).filter (fun s => decide (G2 I P node (p ++ s)))).length * S.length
      ≤ (I.κ * 2 + I.τ * (I.κ + 2)) * S.length ^ (I.κ + I.τ) := by
  have hpl : p.length = I.a1 := tuples_length S _ p hp
  by_cases hw : WordsOk I P p
  · have hne : claim1 I P p ≠ cubeSum (mainTerms I.κ (rp I p) (gch I p) I.ra I.wa I.vt) (I.κ + I.τ) :=
      fun h => (of_decide_eq_false hG) ⟨hw, h⟩
    have hsc := sumcheck_sound_terms_nodes S hS node h0 h1 (I.κ + I.τ)
      (mainTerms I.κ (rp I p) (gch I p) I.ra I.wa I.vt) (mainTerms_valid _ _ _ _ _ _)
      (mainDeg I.κ) (fun m => nodesDistinct_mono node (by unfold mainDeg; split <;> omega) hnd)
      (mainTerms_deg _ _ _ _ _ _) (fun pref => P.main (p ++ pref)) (claim1 I P p) hne
    rw [degSum_mainDeg] at hsc
    refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ (fun s hs hG2 => ?_)))
      hsc
    have hsl : s.length = I.κ + I.τ := tuples_length S _ s hs
    obtain ⟨hc, _, hd, hv⟩ := of_decide_eq_true hG2
    have hul : (p ++ s).length = I.a2 := by rw [List.length_append, hpl, hsl]; rfl
    have hpt : pt1 I (p ++ s) = s := seg_right p s hpl hsl
    have hsplit : pt1 I (p ++ s) = xa I (p ++ s) ++ yc I (p ++ s) := seg_split _ _ _ _
    have hxl : (xa I (p ++ s)).length = I.κ := seg_length _ _ _ (by rw [hul]; offs)
    have hyl : (yc I (p ++ s)).length = I.τ := seg_length _ _ _ (by rw [hul]; offs)
    have hrpl : (rp I p).length = I.τ := by
      unfold rp
      rw [List.length_take]
      offs
    have hc' : run1 I P node (p ++ s) = some (fin1 I P (p ++ s)) := hc
    unfold run1 at hc'
    rw [List.take_left' hpl, claim1_app I P p s (by offs), hpt] at hc'
    apply decide_eq_true
    rw [hc']
    congr 1
    have hs_eq : s = xa I (p ++ s) ++ yc I (p ++ s) := hpt.symm.trans hsplit
    conv => rhs; rw [hs_eq]
    rw [mainTerms_evalMle I.κ (rp I p) (gch I p) I.ra I.wa I.vt _ _ hxl (by rw [hrpl, hyl])]
    unfold fin1
    rw [rp_app I p s (by offs), gch_app I p s (by offs), hv,
      prodTo_congr I.κ (fun b hb => (hd b hb).1.symm),
      prodTo_congr I.κ (fun b hb => (hd b hb).2.symm)]
  · have : (tuples S (I.κ + I.τ)).filter (fun s => decide (G2 I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        have hw' := (of_decide_eq_true h).2.1
        rw [wordsOk_app I P p s (by offs)] at hw'
        exact hw hw')
    rw [this]
    simp

/-- **Stage 3**: the second sum-check, through the field-point `Val` identity. -/
theorem stage3 (S : List R) (hS : S.Nodup) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node (I.κ + 3)) (hwa : ∀ j, j < 2 ^ I.τ → I.wa j < 2 ^ I.κ)
    (p : List R) (hp : p ∈ tuples S I.a2) (hG : decide (G2 I P node p) = false) :
    ((tuples S I.τ).filter (fun s => decide (G3 I P node (p ++ s)))).length * S.length
      ≤ (I.τ * (I.κ + 2)) * S.length ^ I.τ := by
  have hpl : p.length = I.a2 := tuples_length S _ p hp
  by_cases hC : Chk2 I P node p ∧ WordsOk I P p ∧ DigitsOk I P p
  · obtain ⟨hc2, hw, hd⟩ := hC
    have hv : valE I P p ≠ mle I.vt (xa I p ++ yc I p) :=
      fun h => (of_decide_eq_false hG) ⟨hc2, hw, hd, h⟩
    have hxl : (xa I p).length = I.κ := seg_length _ _ _ (by rw [hpl]; offs)
    have hyl : (yc I p).length = I.τ := seg_length _ _ _ (by rw [hpl]; offs)
    let ws : List (Nat → R) :=
      (List.range I.κ).map (fun b j => eqBit ((xa I p).getD b zero) (bitCol I.wa b j))
    let lt : Nat → R := fun j' => ltPoints ((bitsOf I.τ j').map bitVal) (yc I p)
    have hcube : cubeSum (cycleTerms lt I.inc ws) I.τ
        = sumTo (fun j' => mul (prodTo (fun b => eqBit ((xa I p).getD b zero)
            (bitVal (((I.trace j').wa).testBit b))) I.κ)
            (mul (I.inc j') (ltPoints ((bitsOf I.τ j').map bitVal) (yc I p)))) (2 ^ I.τ) := by
      unfold cubeSum
      apply sumTo_congr
      intro j' _
      rw [cycleTerms_eval, prodTabs_range, mul_assoc]
      rfl
    have hne : claim2 I P p ≠ cubeSum (cycleTerms lt I.inc ws) I.τ := by
      intro h
      apply hv
      show valE I P p = mle (valTab I.κ I.init I.trace I.inc) (xa I p ++ yc I p)
      rw [mle_valTab I.κ I.τ I.init I.trace I.inc hwa (xa I p) (yc I p) hxl hyl, ← hcube, ← h]
      unfold claim2
      rw [add_sub_cancel_left]
    have hwsl : ws.length = I.κ := by simp [ws]
    have hsc := sumcheck_sound_terms_nodes S hS node h0 h1 I.τ (cycleTerms lt I.inc ws)
      (cycleTerms_valid _ _ _) (fun _ => I.κ + 2)
      (fun _ => nodesDistinct_mono node (by omega) hnd)
      (fun t ht i => by have := cycleTerms_deg lt I.inc ws t ht i; rw [hwsl] at this; exact this)
      (fun pref => P.cycle (p ++ pref)) (claim2 I P p) hne
    rw [degSum_const _ (I.κ + 2) I.τ 0 (fun _ _ => rfl)] at hsc
    refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ (fun s hs hG3 => ?_)))
      hsc
    have hsl : s.length = I.τ := tuples_length S _ s hs
    obtain ⟨_, _, _, hc3, hd2, hi⟩ := of_decide_eq_true hG3
    have hr2 : r2 I (p ++ s) = s := seg_right p s hpl hsl
    have hc3' : run2 I P node (p ++ s) = some (fin2 I P (p ++ s)) := hc3
    unfold run2 at hc3'
    rw [List.take_left' hpl, claim2_app I P p s (by offs), hr2] at hc3'
    apply decide_eq_true
    rw [hc3']
    congr 1
    have hlt : mle lt s = ltPoints s (yc I p) := by
      have := mle_ltTab s (yc I p) (by rw [hsl, hyl])
      rw [hsl] at this
      exact this
    have hw2 : prodTo (wa2E I P (p ++ s)) I.κ
        = prodTo (fun b => mle (fun j => eqBit ((xa I p).getD b zero) (bitCol I.wa b j)) s) I.κ :=
      prodTo_congr I.κ (fun b hb => by
        rw [← hd2 b hb, xa_app I p s (by offs), hr2, mle_eqBit_col])
    rw [cycleTerms_evalMle, prodMles_range, hlt]
    unfold fin2
    rw [hr2, yc_app I p s (by offs), hi, hr2, hw2]
  · have : (tuples S I.τ).filter (fun s => decide (G3 I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        obtain ⟨a, b, c, _⟩ := of_decide_eq_true h
        rw [chk2_app I P node p s (by offs)] at a
        rw [wordsOk_app I P p s (by offs)] at b
        rw [digitsOk_app I P p s (by offs)] at c
        exact hC ⟨a, b, c⟩)
    rw [this]
    simp

/-- **Stage 4**: the four lane scalars batch the word claims. -/
theorem stage4 (S : List R) (hS : S.Nodup) (p : List R) (hp : p ∈ tuples S I.a3)
    (hG : decide (G3 I P node p) = false) :
    ((tuples S 4).filter (fun s => decide (G4 I P node (p ++ s)))).length * S.length
      ≤ 4 * S.length ^ 4 := by
  have hpl : p.length = I.a3 := tuples_length S _ p hp
  by_cases hC : Chk2 I P node p ∧ Chk3 I P node p ∧ DigitsOk I P p ∧ Digits2Ok I P p
  · obtain ⟨c2, c3, d, d2⟩ := hC
    have hwi : ¬ (WordsOk I P p ∧ incE I P p = mle I.inc (r2 I p)) :=
      fun h => (of_decide_eq_false hG) ⟨c2, h.1, d, c3, d2, h.2⟩
    let as := List.zipWith sub (vals I P p) (trues I p)
    have hasl : as.length = 4 := rfl
    have hne : ∃ a, a ∈ as ∧ a ≠ zero := by
      apply Classical.byContradiction
      intro hno
      have hz : ∀ a, a ∈ as → a = zero :=
        fun a ha => Classical.byContradiction (fun h => hno ⟨a, ha, h⟩)
      apply hwi
      refine ⟨⟨eq_of_sub_eq_zero (hz _ ?_), eq_of_sub_eq_zero (hz _ ?_),
        eq_of_sub_eq_zero (hz _ ?_)⟩, eq_of_sub_eq_zero (hz _ ?_)⟩ <;> simp [as, vals, trues]
    have hlz := lin_zero_count S hS as hne
    rw [hasl] at hlz
    refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ (fun s hs hG4 => ?_)))
      hlz
    have hsl : s.length = 4 := tuples_length S _ s hs
    obtain ⟨_, _, _, _, h3⟩ := of_decide_eq_true hG4
    have hes : es I (p ++ s) = s := seg_right p s hpl hsl
    unfold claim3 at h3
    rw [vals_app I P p s (by offs), trues_app I p s (by offs), hes] at h3
    apply decide_eq_true
    rw [linComb_eq_dot, zero_add]
    show dotList s (List.zipWith sub (vals I P p) (trues I p)) = zero
    rw [dotList_sub s (vals I P p) (trues I p) rfl]
    rw [linComb_eq_dot, linComb_eq_dot, zero_add, zero_add] at h3
    rw [h3, LawfulCommRing.sub_self]
  · have : (tuples S 4).filter (fun s => decide (G4 I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        obtain ⟨a, b, c, d, _⟩ := of_decide_eq_true h
        rw [chk2_app I P node p s (by offs)] at a
        rw [chk3_app I P node p s (by offs)] at b
        rw [digitsOk_app I P p s (by offs)] at c
        rw [digits2Ok_app I P p s (by offs)] at d
        exact hC ⟨a, b, c, d⟩)
    rw [this]
    simp

/-- **Stage 5**: the lane sum-check. -/
theorem stage5 (S : List R) (hS : S.Nodup) (h0 : node 0 = zero) (h1 : node 1 = one)
    (hnd : NodesDistinct node (I.κ + 3)) (hlw : I.lw.length = 6)
    (p : List R) (hp : p ∈ tuples S I.a4) (hG : decide (G4 I P node p) = false) :
    ((tuples S 6).filter (fun s => decide (G5 I P node (p ++ s)))).length * S.length
      ≤ 12 * S.length ^ 6 := by
  have hpl : p.length = I.a4 := tuples_length S _ p hp
  by_cases hC : Chk2 I P node p ∧ Chk3 I P node p ∧ DigitsOk I P p ∧ Digits2Ok I P p
  · obtain ⟨c2, c3, d, d2⟩ := hC
    have h3 : claim3 I P p ≠ linComb zero (trues I p) (es I p) :=
      fun h => (of_decide_eq_false hG) ⟨c2, c3, d, d2, h⟩
    let Ls : List (Nat → R) := [laneFold I.lw I.Lrv (rp I p), laneFold I.lw I.Lwv (rp I p),
      laneFold I.lw I.Linc (rp I p), laneFold I.lw I.Linc (r2 I p)]
    let ts := linTerms (laneVal I.lw) (es I p) Ls
    have hcube : cubeSum ts 6 = dotList (es I p) (trues I p) := by
      unfold cubeSum
      rw [← hlw, sumTo_congr _ (fun u _ => evalTerms_linTerms (laneVal I.lw) (es I p) Ls u),
        sumTo_dot]
      congr 1
      simp only [Ls, List.map_cons, List.map_nil, sum_laneFold, trues, TwistInst.inc]
    have hne : claim3 I P p ≠ cubeSum ts 6 := by
      rw [hcube]
      intro h
      apply h3
      rw [h, linComb_eq_dot, zero_add]
    have hvalid : TermsValid ts := by
      intro t ht f hf
      obtain ⟨c, tab, rfl⟩ := linTerms_mem _ _ _ t ht
      rcases List.mem_cons.mp hf with rfl | hf
      · exact Factor.full_valid _
      · rcases List.mem_singleton.mp hf with rfl
        exact Factor.full_valid _
    have hsc := sumcheck_sound_terms_nodes S hS node h0 h1 6 ts hvalid (fun _ => 2)
      (fun _ => nodesDistinct_mono node (by omega) hnd)
      (fun t ht i => by
        obtain ⟨c, tab, rfl⟩ := linTerms_mem _ _ _ t ht
        exact List.length_filter_le _ _)
      (fun pref => P.lane (p ++ pref)) (claim3 I P p) hne
    rw [degSum_const _ 2 6 0 (fun _ _ => rfl)] at hsc
    refine Nat.le_trans (Nat.mul_le_mul_right _ (length_filter_mono _ _ _ (fun s hs hG5 => ?_)))
      hsc
    have hsl : s.length = 6 := tuples_length S _ s hs
    obtain ⟨⟨_, _, c5⟩, _, _, hl⟩ := of_decide_eq_true hG5
    have hlp : lp I (p ++ s) = s := seg_right p s hpl hsl
    have c5' : run3 I P node (p ++ s) = some (fin3 I P (p ++ s)) := c5
    unfold run3 at c5'
    rw [List.take_left' hpl, claim3_app I P p s (by offs), hlp] at c5'
    apply decide_eq_true
    rw [c5']
    congr 1
    rw [evalMle_linTerms, mle_laneVal I.lw s (by rw [hlw, hsl])]
    unfold fin3
    rw [hlp, es_app I p s (by offs), linComb_eq_dot, zero_add, hl, hlp,
      rp_app I p s (by offs), r2_app I p s (by offs)]
    simp only [Ls, List.map_cons, List.map_nil, mle_laneFold I.lw _ _ s (by rw [hlw, hsl])]
  · have : (tuples S 6).filter (fun s => decide (G5 I P node (p ++ s))) = [] :=
      List.filter_eq_nil_iff.mpr (fun s _ h => by
        obtain ⟨⟨a, b, _⟩, c, d, _⟩ := of_decide_eq_true h
        rw [chk2_app I P node p s (by offs)] at a
        rw [chk3_app I P node p s (by offs)] at b
        rw [digitsOk_app I P p s (by offs)] at c
        rw [digits2Ok_app I P p s (by offs)] at d
        exact hC ⟨a, b, c, d⟩)
    rw [this]
    simp

end Stages

end OneBit

/-! ## 5. The end-to-end statement -/

section Sound

variable {R : Type} [LawfulField R] [DecidableEq R]

open OneBit in
/-- **Soundness of the Twist verifier with one-bit digits.**  For committed address columns
(addresses below `2^kappa` on the `2^tau` cycles), lane-bit word tables on six lane bits, a
public initial memory and any prover strategy: if the trace the columns describe is not
consistent (some read does not return the last write, or `inc` is not the true increment),
then the challenge tuples on which the verifier accepts and every output claim holds on the
columns' extensions number at most `twistErrorNumerator kappa tau kappa 0 0 · |S|^(n - 1)`. -/
theorem twist_one_bit_sound (I : TwistInst R) (S : List R) (hS : S.Nodup) (node : Nat → R)
    (h0 : node 0 = zero) (h1 : node 1 = one) (hnd : NodesDistinct node (I.κ + 3))
    (hra : ∀ j, j < 2 ^ I.τ → I.ra j < 2 ^ I.κ) (hwa : ∀ j, j < 2 ^ I.τ → I.wa j < 2 ^ I.κ)
    (hlw : I.lw.length = 6) (P : TwistProver R)
    (hbad : ¬ (TrueInc I.init I.trace I.inc (2 ^ I.τ) ∧ Consistent I.init I.trace (2 ^ I.τ))) :
    ((tuples S I.a5).filter (fun t => decide (Accepts I P node t ∧ ClaimsHold I P t))).length
        * S.length
      ≤ twistErrorNumerator I.κ I.τ I.κ 0 0 * S.length ^ I.a5 := by
  have h1' := stage1 I P S hS hra hwa hbad
  have h2 := count_compose S I.a1 (I.κ + I.τ) _ _ (fun u => decide (G1 I P u))
    (fun u => decide (G2 I P node u)) h1'
    (fun p hp hG => stage2 I P node S hS h0 h1 hnd p hp hG)
  have h3 := count_compose S I.a2 I.τ _ _ (fun u => decide (G2 I P node u))
    (fun u => decide (G3 I P node u)) h2
    (fun p hp hG => stage3 I P node S hS h0 h1 hnd hwa p hp hG)
  have h4 := count_compose S I.a3 4 _ _ (fun u => decide (G3 I P node u))
    (fun u => decide (G4 I P node u)) h3 (fun p hp hG => stage4 I P node S hS p hp hG)
  have h5 := count_compose S I.a4 6 _ _ (fun u => decide (G4 I P node u))
    (fun u => decide (G5 I P node u)) h4
    (fun p hp hG => stage5 I P node S hS h0 h1 hnd hlw p hp hG)
  have hnum : I.τ + 0 + 1 + (I.κ * 2 + I.τ * (I.κ + 2)) + I.τ * (I.κ + 2) + 4 + 12
      = twistErrorNumerator I.κ I.τ I.κ 0 0 := by
    unfold twistErrorNumerator
    rw [ite_eq_left rfl]
    have e : (I.κ + 3) * I.τ = (I.κ + 2) * I.τ + I.τ := by
      rw [Nat.add_mul, Nat.add_mul]
      omega
    rw [Nat.mul_comm I.τ (I.κ + 2), e]
    generalize (I.κ + 2) * I.τ = m
    omega
  rw [hnum] at h5
  exact h5

end Sound

end Dsig.Piop.Twist
