import Dsig.Sidecar.Bls.Tower
import Dsig.Bls12381.Statement
import Dsig.Bls12381.Schedule

/-!
# `Dsig.Sidecar.Bls.Miller` — the two Miller loops of BLS verification as residuals

`blsVerify` multiplies two Miller loops, `millerLoop apk H` and `millerLoop (-g1) S`
(`Dsig.Bls12381.Pairing`). The circuit runs both over one accumulator `F = f_A · f_B` and commits
every intermediate value, so each check is a quadratic residual over committed slots.

## The specification, step by step

* `mstep Q xP yP b (T, f)` is one iteration of `millerBits` (double, then add `Q` when `b`);
  `millerBits_eq_foldl` and `millerLoop_eq` write the loop as the fold of `mstep` over
  `lowBits xAbs` (`Dsig.Bls12381.Schedule`) followed by the conjugation.
* `dblStep_eq` / `addStep_eq`: with a witnessed slope `l`, an inverse witness `i` for the
  denominator (`(y + y) i = 1`, resp. `(x2 - x1) i = 1`) and the tangent (chord) equations, the
  specification's `dblStep` (`addStep`) gives the committed point and `lineAt … l …`. The inverse
  law on `Fp2` is the hypothesis `hinv` (discharged by `Dsig.Bls12381.Fp2.mul_inv`).
* `fold_mstep2`: if committed points `TA t`, `TB t` and accumulators `F t` satisfy, step by step,
  `mstep … (TA t, f) = (TA (t + 1), f² LA t)`, the same for `B`, and
  `F (t + 1) = F t² · LA t · LB t`, then the two folds end at `TA`, `TB` and `F = f_A · f_B`.

## Residuals

`dblRes` / `addRes` are the tangent / chord equations with the line products `u = l · x_T`,
`v = l · x_P` committed; `lineX` is the line from them (linear in slots); `mulRes` is
`R = A · B` in `Fp12`. `dblRes_sound` / `addRes_sound` / `lineX_ev` read the residuals back as
the specification's steps.
-/

namespace Dsig.Sidecar.Bls

open Dsig.Bls12381 Dsig.Sidecar Lean.Grind

set_option autoImplicit false

/-! ## The specification's loop as a fold -/

/-- One iteration of `millerBits`: double `T` (tangent line), then, when `b`, add `Q`. -/
def mstep (Q : Pt Fp2) (xP yP : Fp) (b : Bool) (s : Pt Fp2 × Fp12) : Pt Fp2 × Fp12 :=
  let (T1, l1) := dblStep s.1 xP yP
  let f1 := s.2 * s.2 * l1
  if b then
    let (T2, l2) := addStep T1 Q xP yP
    (T2, f1 * l2)
  else (T1, f1)

theorem testBit_eq (k j : Nat) : k.testBit j = decide ((k >>> j) % 2 = 1) := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (k / 2 ^ j) with h | h <;> simp [h]

theorem millerBits_succ (Q : Pt Fp2) (xP yP : Fp) (k n : Nat) (s : Pt Fp2 × Fp12) :
    millerBits Q xP yP k (n + 1) s = millerBits Q xP yP k n (mstep Q xP yP (k.testBit n) s) := by
  obtain ⟨T, f⟩ := s
  rw [testBit_eq]
  simp only [millerBits, mstep]
  by_cases h : (k >>> n) % 2 = 1 <;> simp [h]

theorem millerBits_eq_foldl (Q : Pt Fp2) (xP yP : Fp) (k : Nat) : ∀ (n : Nat) (s : Pt Fp2 × Fp12),
    millerBits Q xP yP k n s = ((List.range n).reverse.map k.testBit).foldl (fun s b => mstep Q xP yP b s) s
  | 0, s => rfl
  | n + 1, s => by
    rw [millerBits_succ, millerBits_eq_foldl Q xP yP k n, List.range_succ, List.reverse_append]
    rfl

/-- `millerLoop` at an affine point: the fold of `mstep` over `lowBits xAbs`, conjugated. -/
theorem millerLoop_eq (xP yP : Fp) (Q : Pt Fp2) :
    millerLoop (.aff xP yP) Q =
      Quad.conj ((lowBits xAbs).foldl (fun s b => mstep Q xP yP b s) (Q, 1)).2 := by
  simp only [millerLoop, millerBits_eq_foldl, lowBits]

/-! ## One doubling and one addition -/

section Steps

variable (hinv : ∀ a : Fp2, a ≠ 0 → a * Fp2.inv a = 1)

include hinv in
/-- A slope fixed by `l d = n` with `d` invertible is `n d⁻¹`. -/
theorem slope_eq {l d n : Fp2} (hd : d ≠ 0) (h : l * d = n) : n * Fp2.inv d = l := by
  have := hinv d hd
  rw [← h]; grind

theorem ne_zero_of_mul_eq_one {a i : Fp2} (h : a * i = 1) : a ≠ 0 := by
  intro h0; subst h0
  have : (0 : Fp2) * i = 0 := by grind
  rw [this] at h
  exact absurd (congrArg (fun z : Fp2 => z.c0) h) (by decide)

include hinv in
/-- **Doubling.** The tangent equations with an inverse witness for `2 y` give the
specification's `dblStep`: the doubled point and the tangent line at `P`. -/
theorem dblStep_eq {x y l i dx dy : Fp2} {xP yP : Fp}
    (h1 : l * (y + y) = x * x + x * x + x * x) (h2 : (y + y) * i = 1)
    (h3 : dx = l * l - x - x) (h4 : dy = l * (x - dx) - y) :
    dblStep (.aff x y) xP yP = (.aff dx dy, lineAt x y l xP yP) := by
  have hyy := ne_zero_of_mul_eq_one h2
  have hy : y ≠ 0 := fun h => hyy (by rw [h]; grind)
  have h2y : (2 : Fp2) * y = y + y := by grind
  have hl : 3 * (x * x) * Fp2.inv (2 * y) = l := by
    rw [h2y]; exact slope_eq hinv hyy (by rw [h1]; grind)
  simp only [dblStep, hy, ite_false, hl]
  congr 1
  simp only [Pt.add, ite_true, hyy, ite_false, FieldInv.inv, hl]
  congr 1 <;> grind

include hinv in
/-- **Addition.** The chord equations with an inverse witness for `x2 - x1` give the
specification's `addStep`: the sum and the chord line at `P`. -/
theorem addStep_eq {x1 y1 x2 y2 l i x3 y3 : Fp2} {xP yP : Fp}
    (h1 : l * (x2 - x1) = y2 - y1) (h2 : (x2 - x1) * i = 1)
    (h3 : x3 = l * l - x1 - x2) (h4 : y3 = l * (x1 - x3) - y1) :
    addStep (.aff x1 y1) (.aff x2 y2) xP yP = (.aff x3 y3, lineAt x1 y1 l xP yP) := by
  have hd := ne_zero_of_mul_eq_one h2
  have hx : x1 ≠ x2 := fun h => hd (by rw [h]; grind)
  have hl : (y2 - y1) * Fp2.inv (x2 - x1) = l := slope_eq hinv hd h1
  simp only [addStep, hx, ite_false, hl]
  congr 1
  simp only [Pt.add, hx, ite_false, FieldInv.inv, hl]
  congr 1 <;> grind

end Steps

/-! ## Two loops over one accumulator -/

/-- **Two loops, one accumulator.** If the committed points follow `mstep` with step line
products `LA t`, `LB t`, and the committed accumulator follows `F (t + 1) = F t² · LA t · LB t`,
then after the steps `bs` the two folds hold the committed points and their accumulators
multiply to the committed `F`. -/
theorem fold_mstep2 {QA QB : Pt Fp2} {xA yA xB yB : Fp} (TA TB : Nat → Pt Fp2) (F LA LB : Nat → Fp12) :
    ∀ (bs : List Bool) (t : Nat) (fA fB : Fp12),
    (∀ i, i < bs.length → ∀ f, mstep QA xA yA (bs.getD i false) (TA (t + i), f) =
      (TA (t + i + 1), f * f * LA (t + i))) →
    (∀ i, i < bs.length → ∀ f, mstep QB xB yB (bs.getD i false) (TB (t + i), f) =
      (TB (t + i + 1), f * f * LB (t + i))) →
    (∀ i, i < bs.length → F (t + i + 1) = F (t + i) * F (t + i) * LA (t + i) * LB (t + i)) →
    F t = fA * fB →
    let sA := bs.foldl (fun s b => mstep QA xA yA b s) (TA t, fA)
    let sB := bs.foldl (fun s b => mstep QB xB yB b s) (TB t, fB)
    sA.1 = TA (t + bs.length) ∧ sB.1 = TB (t + bs.length) ∧ F (t + bs.length) = sA.2 * sB.2
  | [], t, fA, fB, _, _, _, h0 => by simpa using h0
  | b :: bs, t, fA, fB, hA, hB, hF, h0 => by
    have eA := hA 0 (by simp) fA
    have eB := hB 0 (by simp) fB
    have eF := hF 0 (by simp)
    simp only [List.getD_cons_zero, Nat.add_zero] at eA eB eF
    simp only [List.foldl_cons, eA, eB]
    have ih := fold_mstep2 TA TB F LA LB bs (t + 1) (fA * fA * LA t) (fB * fB * LB t)
      (fun i hi f => by
        have := hA (i + 1) (by simp; omega) f
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
      (fun i hi f => by
        have := hB (i + 1) (by simp; omega) f
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
      (fun i hi => by
        have := hF (i + 1) (by simp; omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using this)
      (by rw [eF, h0]; grind)
    simp only [List.length_cons]
    rw [show t + (bs.length + 1) = t + 1 + bs.length by omega]
    exact ih

/-! ## Residuals -/

/-- An affine point of the twist held as expressions. -/
structure XPt where
  x : X2
  y : X2
  deriving Repr, Inhabited

namespace XPt

def ev (V : Val) (P : XPt) : Pt Fp2 := .aff (X2.ev V P.x) (X2.ev V P.y)

/-- Four slots from `s`: `x.c0, x.c1, y.c0, y.c1`. -/
def slot (s : Nat) : XPt := ⟨X2.slot s, X2.slot (s + 2)⟩

end XPt

/-- Residuals of `A = B` in `Fp2`. -/
def eq2 (a b : X2) : List Ex := X2.zeros (a - b)

/-- Residuals of `A = B` in `Fp12`. -/
def eq12 (a b : X12) : List Ex := X12.zeros (a - b)

/-- Every residual vanishes. -/
def Vanish (V : Val) (es : List Ex) : Prop := ∀ e ∈ es, Ex.ev V e = 0

theorem vanish_append {V : Val} {a b : List Ex} : Vanish V (a ++ b) ↔ Vanish V a ∧ Vanish V b := by
  simp only [Vanish, List.mem_append]
  exact ⟨fun h => ⟨fun e he => h e (Or.inl he), fun e he => h e (Or.inr he)⟩,
    fun h e he => he.elim (h.1 e) (h.2 e)⟩

theorem eq2_sound {V : Val} {a b : X2} (h : Vanish V (eq2 a b)) : X2.ev V a = X2.ev V b :=
  X2.eq_of_zeros V h

theorem eq12_sound {V : Val} {a b : X12} (h : Vanish V (eq12 a b)) : X12.ev V a = X12.ev V b :=
  X12.eq_of_zeros V h

/-- The tangent at `T` with slope `l` and inverse witness `i` (`(2 y_T) i = 1`) gives `D`; the
line products `u = l x_T` and `v = l x_P`. -/
def dblRes (T : XPt) (l i : X2) (D : XPt) (u v : X2) (xP : Ex) : List Ex :=
  eq2 (l * (T.y + T.y)) (T.x * T.x + T.x * T.x + T.x * T.x) ++ eq2 ((T.y + T.y) * i) X2.one ++
    eq2 D.x (l * l - T.x - T.x) ++ eq2 D.y (l * (T.x - D.x) - T.y) ++
    eq2 u (l * T.x) ++ eq2 v (X2.scale xP l)

/-- The chord through `T` and `Q` with slope `l` and inverse witness `i` (`(x_Q - x_T) i = 1`)
gives `R`; the line products `u = l x_T` and `v = l x_P`. -/
def addRes (T Q : XPt) (l i : X2) (R : XPt) (u v : X2) (xP : Ex) : List Ex :=
  eq2 (l * (Q.x - T.x)) (Q.y - T.y) ++ eq2 ((Q.x - T.x) * i) X2.one ++
    eq2 R.x (l * l - T.x - Q.x) ++ eq2 R.y (l * (T.x - R.x) - T.y) ++
    eq2 u (l * T.x) ++ eq2 v (X2.scale xP l)

/-- The line at `P` through `T`, from the committed products `u = l x_T`, `v = l x_P`. -/
def lineX (T : XPt) (u v : X2) (yP : Ex) : X12 :=
  ⟨⟨u - T.y, -v, X2.zero⟩, ⟨X2.zero, X2.ofEx yP, X2.zero⟩⟩

theorem lineX_ev {V : Val} {T : XPt} {l u v : X2} {xP yP : Ex}
    (hu : X2.ev V u = X2.ev V l * X2.ev V T.x) (hv : X2.ev V v = Quad.ι (Ex.ev V xP) * X2.ev V l) :
    X12.ev V (lineX T u v yP) =
      lineAt (X2.ev V T.x) (X2.ev V T.y) (X2.ev V l) (Ex.ev V xP) (Ex.ev V yP) := by
  simp only [lineX, lineAt, X12.ev, X6.ev, X2.ev_sub, X2.ev_neg, X2.ev_zero, X2.ev_ofEx, hu, hv]
  congr 2
  simp only [Fp.toFp2]; congr 1
  apply Quad.ext <;> simp <;> grind

/-- What `dblRes` gives: the doubling step of the specification, and the line. -/
theorem dblRes_sound (hinv : ∀ a : Fp2, a ≠ 0 → a * Fp2.inv a = 1) {V : Val} {T D : XPt}
    {l i u v : X2} {xP yP : Ex} (h : Vanish V (dblRes T l i D u v xP)) :
    dblStep (T.ev V) (Ex.ev V xP) (Ex.ev V yP) =
      (D.ev V, X12.ev V (lineX T u v yP)) := by
  simp only [dblRes, vanish_append] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have e1 := eq2_sound h1; have e2 := eq2_sound h2; have e3 := eq2_sound h3
  have e4 := eq2_sound h4; have e5 := eq2_sound h5; have e6 := eq2_sound h6
  simp only [X2.ev_mul, X2.ev_add, X2.ev_sub, X2.ev_one, X2.ev_scale] at e1 e2 e3 e4 e5 e6
  rw [lineX_ev e5 e6]
  exact dblStep_eq hinv e1 e2 e3 e4

/-- What `addRes` gives: the addition step of the specification, and the line. -/
theorem addRes_sound (hinv : ∀ a : Fp2, a ≠ 0 → a * Fp2.inv a = 1) {V : Val} {T Q R : XPt}
    {l i u v : X2} {xP yP : Ex} (h : Vanish V (addRes T Q l i R u v xP)) :
    addStep (T.ev V) (Q.ev V) (Ex.ev V xP) (Ex.ev V yP) =
      (R.ev V, X12.ev V (lineX T u v yP)) := by
  simp only [addRes, vanish_append] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have e1 := eq2_sound h1; have e2 := eq2_sound h2; have e3 := eq2_sound h3
  have e4 := eq2_sound h4; have e5 := eq2_sound h5; have e6 := eq2_sound h6
  simp only [X2.ev_mul, X2.ev_sub, X2.ev_one, X2.ev_scale] at e1 e2 e3 e4 e5 e6
  rw [lineX_ev e5 e6]
  exact addStep_eq hinv e1 e2 e3 e4

end Dsig.Sidecar.Bls
