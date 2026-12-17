import Dsig.Sidecar.Bls.Final

/-!
# `Dsig.Sidecar.Bls.Steps` — one Miller step and one square-and-multiply step, as residual sets

A step's committed values are named by handles into slots (`X2`, `XPt`, `X12` expressions); the
step's residuals are a list of expressions, and its soundness lemma reads them back, for any
placement of the handles:

* `MStep`: both Miller loops' doubling (and, when `bit`, addition) plus the accumulator update
  `Sq = F²`, `G = Sq · ℓ_A`, `Fm = G · ℓ_B` (and `G2 = Fm · ℓ'_A`, `F2 = G2 · ℓ'_B`).
  `MStep.sound`: for every `f`, `mstep` of the specification moves `(T_A, f)` to
  `(out_A, f² · L_A)`, likewise for `B`, and `out_F = F² · L_A · L_B`.
* `PStep`: `Sq = d²` and, when `bit`, `M = Sq · c`; `PStep.sound`: `out = sqMul c d bit`.
-/

namespace Dsig.Sidecar.Bls

open Dsig.Bls12381 Dsig.Sidecar Lean.Grind

set_option autoImplicit false

/-- One loop's doubling (or addition) witness: slope, inverse witness, result, line products. -/
structure Lw where
  l : X2
  i : X2
  R : XPt
  u : X2
  v : X2
  deriving Repr, Inhabited

/-- One step of the two Miller loops. Loop `A` runs at `P_A = (xA, yA)` from base `QA`, loop
`B` at `(xB, yB)` from `QB`. -/
structure MStep where
  QA : XPt
  QB : XPt
  xA : Ex
  yA : Ex
  xB : Ex
  yB : Ex
  TA : XPt
  TB : XPt
  F : X12
  dA : Lw
  dB : Lw
  Sq : X12
  G : X12
  Fm : X12
  bit : Bool
  aA : Lw
  aB : Lw
  G2 : X12
  F2 : X12
  deriving Repr, Inhabited

namespace MStep

def res (s : MStep) : List Ex :=
  dblRes s.TA s.dA.l s.dA.i s.dA.R s.dA.u s.dA.v s.xA ++
  dblRes s.TB s.dB.l s.dB.i s.dB.R s.dB.u s.dB.v s.xB ++
  eq12 s.Sq (s.F * s.F) ++ eq12 s.G (s.Sq * lineX s.TA s.dA.u s.dA.v s.yA) ++
  eq12 s.Fm (s.G * lineX s.TB s.dB.u s.dB.v s.yB) ++
  (if s.bit then
    addRes s.dA.R s.QA s.aA.l s.aA.i s.aA.R s.aA.u s.aA.v s.xA ++
    addRes s.dB.R s.QB s.aB.l s.aB.i s.aB.R s.aB.u s.aB.v s.xB ++
    eq12 s.G2 (s.Fm * lineX s.dA.R s.aA.u s.aA.v s.yA) ++
    eq12 s.F2 (s.G2 * lineX s.dB.R s.aB.u s.aB.v s.yB)
  else [])

def outA (s : MStep) : XPt := if s.bit then s.aA.R else s.dA.R
def outB (s : MStep) : XPt := if s.bit then s.aB.R else s.dB.R
def outF (s : MStep) : X12 := if s.bit then s.F2 else s.Fm

/-- The product of loop `A`'s lines in this step. -/
def LA (V : Val) (s : MStep) : Fp12 :=
  X12.ev V (lineX s.TA s.dA.u s.dA.v s.yA) *
    (if s.bit then X12.ev V (lineX s.dA.R s.aA.u s.aA.v s.yA) else 1)

def LB (V : Val) (s : MStep) : Fp12 :=
  X12.ev V (lineX s.TB s.dB.u s.dB.v s.yB) *
    (if s.bit then X12.ev V (lineX s.dB.R s.aB.u s.aB.v s.yB) else 1)

/-- **One Miller step.** If the step's residuals vanish: the specification's `mstep` of each
loop gives the step's output point and multiplies the accumulator by the step's lines, and the
committed output accumulator is `F² · L_A · L_B`. -/
theorem sound (hinv : ∀ a : Fp2, a ≠ 0 → a * Fp2.inv a = 1) {V : Val} {s : MStep}
    (h : Vanish V s.res) :
    (∀ f, mstep (s.QA.ev V) (Ex.ev V s.xA) (Ex.ev V s.yA) s.bit (s.TA.ev V, f) =
      (s.outA.ev V, f * f * s.LA V)) ∧
    (∀ f, mstep (s.QB.ev V) (Ex.ev V s.xB) (Ex.ev V s.yB) s.bit (s.TB.ev V, f) =
      (s.outB.ev V, f * f * s.LB V)) ∧
    X12.ev V s.outF = X12.ev V s.F * X12.ev V s.F * s.LA V * s.LB V := by
  simp only [res, vanish_append] at h
  obtain ⟨⟨⟨⟨⟨hdA, hdB⟩, hSq⟩, hG⟩, hFm⟩, hadd⟩ := h
  have dA := dblRes_sound hinv (yP := s.yA) hdA
  have dB := dblRes_sound hinv (yP := s.yB) hdB
  have eSq := eq12_sound hSq
  have eG := eq12_sound hG
  have eFm := eq12_sound hFm
  simp only [X12.ev_mul] at eSq eG eFm
  have hLA : s.LA V = X12.ev V (lineX s.TA s.dA.u s.dA.v s.yA) *
      (if s.bit then X12.ev V (lineX s.dA.R s.aA.u s.aA.v s.yA) else 1) := rfl
  have hLB : s.LB V = X12.ev V (lineX s.TB s.dB.u s.dB.v s.yB) *
      (if s.bit then X12.ev V (lineX s.dB.R s.aB.u s.aB.v s.yB) else 1) := rfl
  cases hb : s.bit
  · rw [hb] at hLA hLB
    simp only [Bool.false_eq_true, ite_false, Semiring.mul_one] at hLA hLB
    refine ⟨fun f => ?_, fun f => ?_, ?_⟩
    · simp only [mstep, dA, outA, hb, Bool.false_eq_true, ite_false, hLA]
    · simp only [mstep, dB, outB, hb, Bool.false_eq_true, ite_false, hLB]
    · simp only [outF, hb, Bool.false_eq_true, ite_false, eFm, eG, eSq, hLA, hLB]
  · rw [hb] at hLA hLB
    simp only [ite_true] at hLA hLB
    simp only [hb, ite_true, vanish_append] at hadd
    obtain ⟨⟨⟨haA, haB⟩, hG2⟩, hF2⟩ := hadd
    have aA := addRes_sound hinv (yP := s.yA) haA
    have aB := addRes_sound hinv (yP := s.yB) haB
    have eG2 := eq12_sound hG2
    have eF2 := eq12_sound hF2
    simp only [X12.ev_mul] at eG2 eF2
    refine ⟨fun f => ?_, fun f => ?_, ?_⟩
    · simp only [mstep, dA, aA, outA, hb, ite_true, hLA]; grind
    · simp only [mstep, dB, aB, outB, hb, ite_true, hLB]; grind
    · simp only [outF, hb, ite_true, eF2, eG2, eFm, eG, eSq, hLA, hLB]; grind

end MStep

/-- One square-and-multiply step of `c ^ |x|`: `Sq = d²`, and `M = Sq · c` when `bit`. -/
structure PStep where
  c : X12
  d : X12
  Sq : X12
  bit : Bool
  M : X12
  deriving Repr, Inhabited

namespace PStep

def res (s : PStep) : List Ex :=
  eq12 s.Sq (s.d * s.d) ++ (if s.bit then eq12 s.M (s.Sq * s.c) else [])

def out (s : PStep) : X12 := if s.bit then s.M else s.Sq

/-- **One square-and-multiply step.** -/
theorem sound {V : Val} {s : PStep} (h : Vanish V s.res) :
    X12.ev V s.out = sqMul (X12.ev V s.c) (X12.ev V s.d) s.bit := by
  simp only [res, vanish_append] at h
  obtain ⟨hSq, hM⟩ := h
  have eSq := eq12_sound hSq
  simp only [X12.ev_mul] at eSq
  cases hb : s.bit
  · simp only [out, sqMul, hb, Bool.false_eq_true, ite_false, eSq]
  · simp only [hb, ite_true] at hM
    have eM := eq12_sound hM
    simp only [X12.ev_mul] at eM
    simp only [out, sqMul, hb, ite_true, eM, eSq]

end PStep

end Dsig.Sidecar.Bls
