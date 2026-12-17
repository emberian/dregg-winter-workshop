import Dsig.Bls12381.Curve

/-!
# `Dsig.Bls12381.Endo` — the `G1` membership test by the GLV endomorphism

`endo (x, y) = (β x, y)` with `β` a primitive cube root of unity in `Fp` is an automorphism of
`E1 : y² = x³ + 4`. With the curve parameter `z = -xAbs` (`Dsig.Bls12381.Field`),
`r = z⁴ - z² + 1`, and a point `P` of `E1` lies in `G1` exactly when `endo P = -[z²] P`
(Scott, "A note on group membership tests for G1, G2 and GT on BLS pairing-friendly curves",
ePrint 2021/1130; blst's test). As two ladders by `xAbs` (64 bits, Hamming weight 6) that is 126
doublings and 10 additions, against 254 doublings and 133 additions for `[r] P = O`.

`EndoG1` states the direction a circuit needs: every point of `E1` that passes the test is in
`G1`. (The converse, that every point of `G1` passes, is `DsigReal.Bls12381Group.endo_of_inG1`;
it uses `r_prime` and `endoTest_g1` from here.) Its proof uses the group law of `E1` and lives in the Mathlib package
(`DsigReal.Bls12381Group.endoG1`, `dsig-v2/lean-real`): the three points of `E1` on a
horizontal line sum to `O`, so `P + endo P + endo² P = O`; `endo` is additive, so the test gives
`endo² P = [z⁴] P` and hence `[z⁴ - z² + 1] P = O`. `Dsig` stays Mathlib-free, so its consumers
(`Dsig.Sidecar.Bls.Key`) take `EndoG1` as a hypothesis that `DsigReal` discharges.
-/

namespace Dsig.Bls12381

open Lean.Grind

set_option autoImplicit false

/-- The primitive cube root of unity in `Fp` for which `endo` acts on `G1` as `-[xAbs²]`
(the other one, `β²`, acts as `[xAbs² - 1]`). -/
def beta : Fp :=
  0x5f19672fdf76ce51ba69c6076a0f77eaddb3a93be6f89688de17d813620a00022e01fffffffefffe

/-- `endo (x, y) = (β x, y)`, `endo O = O`. -/
def endo : Pt Fp → Pt Fp
  | .inf => .inf
  | .aff x y => .aff (beta * x) y

/-- The `G1` test: `[xAbs] ([xAbs] P) = -endo P`, that is `endo P = -[z²] P`. -/
def EndoTest (P : Pt Fp) : Prop := Pt.smul xAbs (Pt.smul xAbs P) = Pt.neg (endo P)

instance (P : Pt Fp) : Decidable (EndoTest P) := by unfold EndoTest; infer_instance

/-- **The endomorphism test decides `G1` membership on `E1`** (one direction): a point of `E1`
that passes `EndoTest` is in `G1`. Proved from the group law of `E1` in
`DsigReal.Bls12381Group.endoG1`. -/
def EndoG1 : Prop := ∀ P : Pt Fp, Pt.OnCurve b1 P → EndoTest P → InG1 P

/-- `β` is a root of `X² + X + 1`. -/
theorem beta_cube_root : beta * beta + beta + 1 = 0 := by decide

/-- `β ≠ 1`. -/
theorem beta_ne_one : beta ≠ 1 := by decide

/-- `r = xAbs⁴ - xAbs² + 1`. -/
theorem r_eq : r = xAbs ^ 4 - xAbs ^ 2 + 1 := by decide

open Dsig.Sidecar.Prime in
/-- A primality certificate for `r`: Pocklington steps over the factorisation
`r - 1 = 2^32 · 3 · 11 · 19 · 10177 · 125527 · 859267 · 906349² · 2508409 · 2529403 · 52437899 ·
254760293²`, with trial division below `2^20`. -/
def rCert : Cert where
  n := r
  chain := [
    .trial 2, .trial 3, .trial 7, .trial 11, .trial 19, .trial 23, .trial 43, .trial 79,
    .trial 10177, .trial 18329, .trial 110573, .trial 125527, .trial 609743, .trial 859267,
    .trial 906349,
    .pock 2508409 11 [(2, 3), (3, 4), (7, 2), (79, 1)],
    .pock 2529403 2 [(2, 1), (3, 1), (23, 1), (18329, 1)],
    .pock 52437899 2 [(2, 1), (43, 1), (609743, 1)],
    .pock 2653753 5 [(2, 3), (3, 1), (110573, 1)],
    .pock 63690073 7 [(2, 3), (3, 1), (2653753, 1)],
    .pock 254760293 2 [(2, 2), (63690073, 1)],
    .pock r 7 [(2, 32), (3, 1), (11, 1), (19, 1), (10177, 1), (125527, 1), (859267, 1),
      (906349, 2), (2508409, 1), (2529403, 1), (52437899, 1), (254760293, 2)]]

/-- `r` is prime. -/
theorem r_prime : Dsig.Sidecar.Prime.IsPrime r :=
  Dsig.Sidecar.Prime.check_sound (c := rCert) (by decide +kernel)

/-- `g1` passes the test (the kernel evaluates both ladders). -/
theorem endoTest_g1 : EndoTest g1 := by decide +kernel

/-- The point of `E1` with abscissa `x` and the square root `Fp.sqrt?` picks, if there is one. -/
def liftX (x : Fp) : Option (Pt Fp) := (Fp.sqrt? (x * x * x + b1)).map (Pt.aff x)

/-! ## Known answers -/

#guard decide (EndoTest g1)
#guard decide (EndoTest (Pt.smul 12345 g1))
#guard decide (EndoTest .inf)
-- the other cube root of unity gives `[xAbs² - 1]` on `g1`, not `-[xAbs²]`
#guard Pt.add (Pt.smul xAbs (Pt.smul xAbs g1)) (Pt.neg g1) =
  (match g1 with | .aff x y => Pt.aff (beta * beta * x) y | .inf => .inf)
-- points of `E1` outside `G1` fail the test, as `InG1` says
#guard [4, 5, 6].all fun (x : Fp) => match liftX x with
  | some P => decide (Pt.OnCurve b1 P) && !decide (EndoTest P) && !decide (InG1 P)
  | none => false
-- `P + endo P + endo² P = O`
#guard Pt.add (Pt.add g1 (endo g1)) (endo (endo g1)) = .inf

end Dsig.Bls12381
