import Dsig.Spine.BinPcsVerify

/-!
# `Dsig.Spine.Radix4FftGkr`: the transparent radix-four FFT-GKR verifier

`verify` is `Radix4FftGkrSpec::verify_in` (`dsig-sheetpan/src/fft_gkr.rs`)
in the transparent mode (`Plain`), written over any commutative ring `F`
with an embedding `emb` of `GF(2^64)`: at `F = BinExt320` and
`emb = BinExt::from_gf64` it is the Rust function, with `^` read as `+`.
It makes the same checks in the same order and returns the same obligation.

The transcript enters as what the verifier draws from it: `ch k` is the
`k`-th challenge `verify_in` draws (`r0`, then `r_batch`, then per layer its
round challenges and its two betas). Which duplex outputs those are, and
that the values the prover sent were absorbed before them, is the
transcript's statement, not this file's.

Users: `Dsig.Sheetpan.FftSound.verifies` (a table satisfying the in-circuit
finals of the sheetpan Step key, with its transcript recorded where the
rows read it, makes this verifier accept with the obligation the rows
output), and any transparent child that verifies an FFT-GKR argument.
-/

namespace Dsig.Spine.Radix4FftGkr

open Lean.Grind Dsig.BinField

set_option autoImplicit false

/-- The fields of `Radix4FftGkrSpec` that `verify_in` reads. (`order`,
    `cw_seg`, `coeffs_seg` and `coeffs_sub` place the codeword and the
    coefficients in the table; the verifier does not read them.) -/
structure Spec where
  d0 : Nat
  totalFolds : Nat
  finalVars : Nat
  logInvRate : Nat
  batchVars : Nat
  deriving Repr, DecidableEq

/-- `d_final`. -/
def Spec.d (s : Spec) : Nat := s.finalVars + s.logInvRate
/-- `num_layers`. -/
def Spec.layers (s : Spec) : Nat := s.finalVars / 2
/-- `q_bits` of layer `l`: its rounds. -/
def Spec.q (s : Spec) (l : Nat) : Nat := s.d - 2 * l - 2
/-- `Subspaces::coset(d0, total_folds + final_vars)`. -/
def Spec.subs (s : Spec) : BinPcsVerify.Subspaces := BinPcsVerify.twBases s.d0 (s.totalFolds + s.finalVars)

/-- `Subspaces::step_basis(step)`. -/
def stepBasis (subs : BinPcsVerify.Subspaces) (step : Nat) : List GF2_64 := (subs[step]?.map (·.2)).getD []

section model
variable {F : Type} [CommRing F]

/-- `Radix4FftLayerProof`: `[c0, c2, c3, c4]` per round, and the four finals. -/
structure Layer (F : Type) where
  rounds : List (F × F × F × F)
  finals : F × F × F × F

/-- `Radix4FftGkrProof`. -/
structure Proof (F : Type) where
  cwVal : F
  layers : List (Layer F)

/-- `Radix4FftGkrObligation`. -/
structure Obligation (F : Type) where
  r0 : List F
  rBatch : List F
  rCoeffs : List F
  cwVal : F
  coeffsVal : F

/-- One round of `verify_in`: `deg4_monomial_next_claim` as the verifier
    writes it, linear in the claim and the message. -/
def roundNext (claim : F) (m : F × F × F × F) (r : F) : F :=
  let r2 := r * r
  m.1 + claim * r + m.2.1 * (r2 + r) + m.2.2.1 * (r2 * r + r) + m.2.2.2 * (r2 * r2 + r)

/-- A layer's rounds from `claim`, with challenges `rho`. -/
def chain : F → List (F × F × F × F) → List F → F
  | claim, m :: ms, r :: rs => chain (roundNext claim m r) ms rs
  | claim, _, _ => claim

/-- `dsig_field::poly::eq_eval`: `Π (1 - x - y + 2 x y)`. -/
def eqEval : List F → List F → F
  | x :: xs, y :: ys => (1 - x - y + x * y + x * y) * eqEval xs ys
  | _, _ => 1

/-- `xs.enumerate().fold(acc, |acc, (u, x)| acc + x * B(j + u))`. -/
def interp (B : Nat → F) : Nat → List F → F → F
  | _, [], acc => acc
  | j, x :: xs, acc => interp B (j + 1) xs (acc + x * B j)

/-- The right side of a layer's final check, at the point's first two
    coordinates `rU0 rU1`, the coordinates `rJ` its rounds bind, round
    challenges `rho` and finals `v`, for FFT steps `step0` and `step0 + 1`. -/
def layerRhs (emb : GF2_64 → F) (subs : BinPcsVerify.Subspaces) (step0 : Nat) (rU0 rU1 : F)
    (rJ rho : List F) (v : F × F × F × F) : F :=
  let basis0 := (stepBasis subs step0).map emb
  let basis1 := (stepBasis subs (step0 + 1)).map emb
  let aVal := interp (fun u => basis0.getD (u + 1) 0) 0 rho (rU0 + emb (BinPcsVerify.twiddle subs step0 0))
  let bVal := interp (fun u => basis1.getD u 0) 0 rho (emb (BinPcsVerify.twiddle subs (step0 + 1) 0))
  let u1k := rU1 * basis0.getD 0 0
  let bU1 := bVal + rU1
  let aU1k := aVal + u1k
  let c11 := aVal * bU1 + u1k * (bVal + 1)
  let eq := eqEval rJ rho
  v.1 * eq + v.2.1 * (bU1 * eq) + v.2.2.1 * (aU1k * eq) + v.2.2.2 * (c11 * eq)

/-- The next layer's claim from the finals and the two betas. -/
def foldFinals (b0 b1 : F) (v : F × F × F × F) : F :=
  let lo := v.1 * (1 + b0) + v.2.1 * b0
  let hi := v.2.2.1 * (1 + b0) + v.2.2.2 * b0
  lo * (1 + b1) + hi * b1

variable [DecidableEq F] (emb : GF2_64 → F) (s : Spec) (ch : Nat → F)

/-- Layers `l, l + 1, …` from point `r` and claim `v`, drawing from
    challenge `pos` on: the last point and claim, or `none` at the first
    refusal. -/
def verifyLayers : Nat → Nat → List F → F → List (Layer F) → Option (List F × F)
  | _, _, r, v, [] => some (r, v)
  | l, pos, r, v, lp :: rest =>
    let q := s.q l
    if lp.rounds.length ≠ q then none else
    let rho := (List.range q).map fun j => ch (pos + j)
    let claim := chain v lp.rounds rho
    let rhs := layerRhs emb s.subs (s.totalFolds + 2 * l) (r.getD 0 0) (r.getD 1 0) ((r.drop 2).take q) rho
      lp.finals
    if claim + rhs = 0 then
      let b0 := ch (pos + q)
      let b1 := ch (pos + q + 1)
      verifyLayers (l + 1) (pos + q + 2) (rho ++ [b0, b1] ++ r.drop (2 + q)) (foldFinals b0 b1 lp.finals) rest
    else none

/-- **`Radix4FftGkrSpec::verify_in`, transparent.** -/
def verify (pf : Proof F) : Option (Obligation F) :=
  if pf.layers.length ≠ s.layers then none else
  let r0 := (List.range s.d).map ch
  let rBatch := (List.range s.batchVars).map fun k => ch (s.d + k)
  match verifyLayers emb s ch 0 (s.d + s.batchVars) r0 pf.cwVal pf.layers with
  | none => none
  | some (r, v) =>
    some { r0, rBatch, rCoeffs := (List.range s.finalVars).map fun k => r.getD (s.d - 1 - k) 0,
           cwVal := pf.cwVal, coeffsVal := v }

end model

end Dsig.Spine.Radix4FftGkr
