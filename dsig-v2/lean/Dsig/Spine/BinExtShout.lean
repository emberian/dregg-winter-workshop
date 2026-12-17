import Dsig.Spine.Sumcheck
import Dsig.BinField.GF2_64

/-!
# `Dsig.Spine.BinExtShout`: the BinExtShout verifier

`verify` is `BinExtShoutSpec::verify` (`dsig-sheetpan/src/bshout.rs`) over
any commutative ring `F` with interpolation nodes and an inverse (see
`Dsig.Spine.Sumcheck`): at `F = BinExt320` it is the Rust function, with
`^` read as `+`. It makes the same checks in the same order and returns the
same obligation: the degree-two `k` rounds from the read claim and
`f_k = t_val * e_val`; the degree-`(d + 1)` product rounds from `e_val`
and `f_prod = eq(tau_i, r_i) * Π prod_finals`; the degree-three one-hot
rounds from zero and `f_oh = (Σ_{m < d} eq_table(tau_m)[m] *
eq_table(z_m)[m]) * eq(tau_i2, z_i) * one_hot_poly(oh_finals, beta)`; then
the indicator target `Σ_k gamma^k x_k` over the product and one-hot finals.

The transcript enters as what the verifier draws from it, in order
(`Draws`): `tau_i`, the `k` round challenges, the product round
challenges, `tau_m`, `tau_i2`, `beta`, the one-hot round challenges,
`gamma`. Which duplex outputs those are is the transcript's statement.

Users: `Dsig.Sheetpan.BsSound.verifies` (the in-circuit finals of the
sheetpan Step key finish this verifier).
-/

namespace Dsig.Spine.BinExtShout

open Lean.Grind Dsig.Spine.Sumcheck

set_option autoImplicit false

/-- The fields of `BinExtShoutSpec` that `verify` reads. -/
structure Spec where
  logK : Nat
  logN : Nat
  deriving Repr, DecidableEq

/-- `digits`. -/
def Spec.digits (s : Spec) : Nat := s.logK / 2
/-- `digit_vars`: `digits.next_power_of_two().trailing_zeros().max(1)`, the
    least `k` with `digits ≤ 2^k`, at least one. -/
def Spec.digitVars (s : Spec) : Nat := max (((List.range 64).find? fun k => s.digits ≤ 2 ^ k).getD 64) 1

/-! ## Positions of the draws -/

def Spec.kAt (s : Spec) : Nat := s.logN
def Spec.prodAt (s : Spec) : Nat := s.kAt + s.logK
def Spec.tauMAt (s : Spec) : Nat := s.prodAt + s.logN
def Spec.tauI2At (s : Spec) : Nat := s.tauMAt + s.digitVars
def Spec.betaAt (s : Spec) : Nat := s.tauI2At + s.logN
def Spec.ohAt (s : Spec) : Nat := s.betaAt + 1
def Spec.gammaAt (s : Spec) : Nat := s.ohAt + s.digitVars + s.logN

section model
variable {F : Type} [CommRing F]

/-- `BinExtShoutProof`. -/
structure Proof (F : Type) where
  read : F
  kRounds : List (F × F)
  tVal : F
  eVal : F
  prodRounds : List (List F)
  prodFinals : List F
  ohRounds : List (List F)
  ohFinals : Fin 6 → F

/-- `BinExtShoutObligation`. -/
structure Obligation (F : Type) where
  tauI : List F
  rK : List F
  rI : List F
  zM : List F
  zI : List F
  gammaInd : F
  read : F
  tVal : F
  indTarget : F

/-- `one_hot_poly`. -/
def oneHot (v : Fin 6 → F) (beta : F) : F :=
  let r0 := v 0
  let r1 := v 1
  let r2 := v 2
  let r3 := v 3
  let a0 := v 4
  let a1 := v 5
  let e1 := r0 + r1 + r2 + r3 + 1
  let e2 := r0 * (r1 + r2 + r3) + r1 * (r2 + r3) + r2 * r3
  e1 + beta * (e2 + beta * ((a0 + r1 + r3) + beta * (a1 + r2 + r3)))

/-- `Σ_k gamma^k x_k`, as `verify` folds it: `gp` from one, times `gamma` per term. -/
def gammaSum (gamma : F) (xs : List F) : F :=
  (xs.foldl (fun (acc : F × F) x => (acc.1 + acc.2 * x, acc.2 * gamma)) (0, 1)).1

/-- The draws `count` from position `at`. -/
def draws (ch : Nat → F) (at' count : Nat) : List F := (List.range count).map fun i => ch (at' + i)

variable [DecidableEq F] (node : Nat → F) (inv : F → F) (s : Spec) (ch : Nat → F)

/-- **`BinExtShoutSpec::verify`.** -/
def verify (pf : Proof F) : Option (Obligation F) := do
  let d := s.digits
  let dv := s.digitVars
  if pf.prodFinals.length ≠ d then none
  let tauI := draws ch 0 s.logN
  let (rK, fK) ← verifyQuad pf.read pf.kRounds s.logK ch s.kAt
  if fK ≠ pf.tVal * pf.eVal then none
  let (rI, fProd) ← verifyRounds node inv pf.eVal pf.prodRounds s.logN (d + 1) ch s.prodAt
  let prodAll := pf.prodFinals.foldl (· * ·) 1
  if fProd ≠ eqEval tauI rI * prodAll then none
  let tauM := draws ch s.tauMAt dv
  let tauI2 := draws ch s.tauI2At s.logN
  let beta := ch s.betaAt
  let (zp, fOh) ← verifyRounds node inv 0 pf.ohRounds (dv + s.logN) 3 ch s.ohAt
  let zM := zp.take dv
  let zI := zp.drop dv
  let mDot := (List.range d).foldl (fun acc m => acc + eqAt tauM m * eqAt zM m) 0
  if fOh ≠ (mDot * eqEval tauI2 zI) * oneHot pf.ohFinals beta then none
  let gamma := ch s.gammaAt
  some { tauI, rK, rI, zM, zI, gammaInd := gamma, read := pf.read, tVal := pf.tVal,
         indTarget := gammaSum gamma (pf.prodFinals ++ List.ofFn pf.ohFinals) }

end model

end Dsig.Spine.BinExtShout
