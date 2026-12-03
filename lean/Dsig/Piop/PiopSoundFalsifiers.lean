/-
# `Dsig.Piop.PiopSoundFalsifiers` — the zerocheck theorem's hypotheses are inhabited, and its falsifiers

On a one-table descriptor (`toy`: one committed column `x` on two rows and the booleanity gate
`x (1 - x)`), over `Fp61` with `ι = id`:

* `toy_honest_accepts`: with the satisfying column `x = [0, 1]` and the honest prover, the
  interactive verifier accepts and every claim holds on the column: the setting of
  `zerocheck_sound` is not vacuous.
* `toy_bad_hbad`: with `x = [2, 0]`, `Sat` fails and `zerocheck_sound`'s hypothesis `hbad` holds.
* `falsifier_zerocheck_final_check`: a zerocheck without the final check
  `reduced = eq(tau, r) · Σ gamma^j gate_j(evals)` accepts the all-zero sum-check with true
  claims on `x = [2, 0]`; the real zerocheck rejects the same run.
* `falsifier_zerocheck_claims`: the real zerocheck accepts a run on `x = [2, 0]` whose evaluation
  claim is false (the prover sends the value that makes the final check pass); `ClaimsOk`
  fails on it, so the theorem's conjunct `ClaimsOk` is what excludes it.

`FpHom` for the `Ext5` embedding (`ext5Base_hom`) is the instance the Rust field needs.
-/
import Dsig.Piop.PiopSound
import Dsig.Piop.PiopFs

namespace Dsig.Piop.Verifier

open Dsig.Ir Dsig.Piop.Twist CommRingOps LawfulCommRing

set_option autoImplicit false

/-! ## `ι` for `Ext5` and for `Fp61` -/

theorem ext5Base_hom : FpHom PiopFs.ext5Base where
  map_zero := by decide
  map_one := by decide
  inj a b h := by
    have := congrArg Ext5.c0 h
    exact this
  map_zero' := by decide
  map_one' := by decide
  map_add a b := by
    apply Ext5.ext <;> simp [PiopFs.ext5Base, CommRingOps.add, Ext5.add] <;> rfl
  map_mul a b := by
    have hz : Fp61.zero = (CommRingOps.zero : Fp61) := rfl
    have hm : ∀ x y : Fp61, Fp61.mul x y = CommRingOps.mul x y := fun _ _ => rfl
    apply Ext5.ext <;>
      simp [PiopFs.ext5Base, CommRingOps.mul, Ext5.mul, Ext5.actCoeffs, Ext5.toCoeffs, Ext5.scale,
        Ext5.shiftX, Ext5.add, Ext5.zero] <;>
      simp only [hz, hm, LawfulCommRing.mul_zero, LawfulCommRing.zero_mul, LawfulCommRing.add_zero,
        LawfulCommRing.zero_add] <;> rfl
  map_neg a := by
    apply Ext5.ext <;> simp [PiopFs.ext5Base, CommRingOps.neg, Ext5.neg] <;> rfl
  map_sub a b := by
    apply Ext5.ext <;> simp [PiopFs.ext5Base, CommRingOps.sub, Ext5.sub, Ext5.add, Ext5.neg] <;>
      first
      | exact LawfulCommRing.sub_eq_add_neg a b
      | rfl

theorem id_hom : FpHom (id : Fp61 → Fp61) where
  map_zero := rfl
  map_one := rfl
  inj _ _ h := h
  map_zero' := rfl
  map_one' := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl
  map_neg _ := rfl
  map_sub _ _ := rfl

/-! ## The toy descriptor -/

def toy : CanonicalDescriptor :=
  { tables := [{ name := "t", logRows := 1, columns := [.committed "x"] }]
    polyGates := [mkBoolGate "b" "t" "x"]
    logupPulls := [], linmemBuses := [], beforeBounds := [], keccakCalls := [] }

def colX (vs : List Nat) : TableAssignment := fun _ _ j => Fp61.ofNat (vs.getD j 0)

def f (n : Nat) : Fp61 := Fp61.ofNat n

/-- Challenges `alpha, beta, gamma, tau, r`. -/
def toyU : List Fp61 := [f 11, f 12, f 13, f 3, f 5]

/-- A prover sending one round message and one evaluation. -/
def toyP (round : List Fp61) (eval : Fp61) : List Fp61 → Nat → List Fp61 :=
  fun _ k => if k = 0 then round else [eval]

def toyS : ISt Fp61 := ⟨[], toyU, 0⟩

/-- The honest round message for `x = [0, 1]`: `eq(3, X) · X (1 - X)` vanishes on `{0, 1}`, so
the claim `0` is right; its values at `0, 2, 3` are `0, eq(3,2)·2·(-1), eq(3,3)·3·(-2)`. -/
def honestRound : List Fp61 :=
  let eq3 := fun (y : Fp61) => add (mul (f 3) y) (mul (sub one (f 3)) (sub one y))
  [zero, mul (eq3 (f 2)) (mul (f 2) (sub one (f 2))), mul (eq3 (f 3)) (mul (f 3) (sub one (f 3)))]

/-- `x~(5)` for `x = [0, 1]`. -/
def honestEval : Fp61 := f 5

theorem toy_honest_accepts :
    (match verify (id : Fp61 → Fp61) (interactive (toyP honestRound honestEval)) toy (colX []) [] toyS with
    | .ok cls => decide (ClaimsOk id toy (colX []) (colX [0, 1]) [] cls) && cls.length == 1
    | .error _ => false) = true := by
  decide +kernel

theorem toy_bad_unsat : ¬ Sat toy (colX []) (colX [2, 0]) := by decide

theorem toy_bad_hbad :
    ∃ g ∈ gatesOf toy 0, ∃ x, x < 2 ^ (zcTable toy 0).logRows ∧
      evalF id (fun nm => zcTab id toy (colX []) (colX [2, 0]) [] 0 nm x) g.expr ≠ zero :=
  ⟨mkBoolGate "b" "t" "x", by decide, 0, by decide, by decide⟩

theorem toy_hdeg : zcDeg toy 0 + 1 ≤ p61 := by decide

/-! ## Falsifiers -/

/-- The zerocheck without its final check. -/
def zerocheckNoFinal {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) {σ : Type}
    (ch : Chan F σ) (d : CanonicalDescriptor) (pub : TableAssignment) (deferred : List (Nat × Nat))
    (ti : Nat) (s : σ) : Except Err (List (Claim F) × σ) := do
  let t := d.tables.getD ti ⟨"", 0, []⟩
  let gs := gatesOf d ti
  let (_, s) ← ch.draw s
  let (_, s) ← zerocheckV.drawN ch t.logRows s
  let deg := (gs.map (fun g => exprDegree g.expr)).foldr max 0 + 1
  let ((pt, _), s) ← sumcheckV ι ch deg t.logRows zero [] s
  let refs := refsOf t (gs.flatMap (fun g => exprNames g.expr))
  let ((_, cls), s) ← readEvals ι ch d pub deferred ti refs pt s
  .ok (cls, s)

/-- `x~(5)` for `x = [2, 0]`: `2 + 5 (0 - 2)`. -/
def badEval : Fp61 := add (f 2) (mul (f 5) (sub zero (f 2)))

def toyS2 : ISt Fp61 := ⟨[f 11, f 12], [f 13, f 3, f 5], 0⟩

theorem falsifier_zerocheck_final_check :
    (match zerocheckNoFinal id (interactive (toyP [zero, zero, zero] badEval)) toy (colX []) [] 0 toyS2 with
      | .ok (cls, _) => decide (ClaimsOk id toy (colX []) (colX [2, 0]) [] cls)
      | .error _ => false) = true ∧
    (match zerocheckV id (interactive (toyP [zero, zero, zero] badEval)) toy (colX []) [] 0 toyS2 with
      | .error (.zerocheck 0) => true
      | _ => false) = true := by
  decide +kernel

/-- The evaluation that passes the final check after the all-zero sum-check: `v` with
`v (1 - v) = 0`, i.e. `v = 0`. -/
theorem falsifier_zerocheck_claims :
    (match zerocheckV id (interactive (toyP [zero, zero, zero] zero)) toy (colX []) [] 0 toyS2 with
      | .ok (cls, _) => !decide (ClaimsOk id toy (colX []) (colX [2, 0]) [] cls)
      | .error _ => false) = true := by
  decide +kernel

/-- The zerocheck with every gate weight `1` instead of `gamma^j`. -/
def zerocheckNoGamma {F : Type} [LawfulField F] [DecidableEq F] (ι : Fp61 → F) {σ : Type}
    (ch : Chan F σ) (d : CanonicalDescriptor) (pub : TableAssignment) (deferred : List (Nat × Nat))
    (ti : Nat) (s : σ) : Except Err (List (Claim F) × σ) := do
  let t := d.tables.getD ti ⟨"", 0, []⟩
  let gs := gatesOf d ti
  let (_, s) ← ch.draw s
  let gp := List.replicate gs.length one
  let (tau, s) ← zerocheckV.drawN ch t.logRows s
  let deg := (gs.map (fun g => exprDegree g.expr)).foldr max 0 + 1
  let ((pt, red), s) ← sumcheckV ι ch deg t.logRows zero [] s
  let refs := refsOf t (gs.flatMap (fun g => exprNames g.expr))
  let ((value, cls), s) ← readEvals ι ch d pub deferred ti refs pt s
  if red = mul (eqPt tau pt) (gateComb ι gs gp (envOf t value)) then .ok (cls, s)
  else .error (.zerocheck ti)

/-- Two gates `x` and `-x`: unweighted they cancel on every row. -/
def toyCancel : CanonicalDescriptor :=
  { toy with polyGates := [⟨"g1", "t", .col "x"⟩, ⟨"g2", "t", .neg (.col "x")⟩] }

theorem toyCancel_unsat : ¬ Sat toyCancel (colX []) (colX [1, 1]) := by decide

/-- `x~(5)` for `x = [1, 1]`. -/
def onesEval : Fp61 := f 1

/-- **`gamma` batching falsifier.** On `x = [1, 1]` (both gates nonzero), the unweighted zerocheck
accepts the all-zero sum-check (the unweighted sum is identically zero) with a true claim; the
real zerocheck rejects the same run (`(1 - gamma) x~(r) ≠ 0` at `gamma = 13`). -/
theorem falsifier_zerocheck_gamma :
    (match zerocheckNoGamma id (interactive (toyP [zero, zero] onesEval)) toyCancel (colX []) [] 0 toyS2 with
      | .ok (cls, _) => decide (ClaimsOk id toyCancel (colX []) (colX [1, 1]) [] cls)
      | .error _ => false) = true ∧
    (match zerocheckV id (interactive (toyP [zero, zero] onesEval)) toyCancel (colX []) [] 0 toyS2 with
      | .error (.zerocheck 0) => true
      | _ => false) = true := by
  decide +kernel

end Dsig.Piop.Verifier
