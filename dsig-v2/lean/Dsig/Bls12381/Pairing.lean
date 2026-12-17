import Dsig.Bls12381.HashToCurve

/-!
# `Dsig.Bls12381.Pairing` — the optimal ate pairing and aggregate verification

* `line T λ P`: the line of slope `λ` (computed on the twist `E2`) through `T`, evaluated at
  `P ∈ E1` through the untwisting `ψ (x, y) = (x w⁻², y w⁻³)` (`w⁶ = ξ`) and scaled by `w³`:
  `yP w³ - λ xP w² + (λ xT - yT)`. The scaling and the vertical lines lie in proper subfields of
  `Fp12`, which the final exponentiation sends to `1`.
* `millerLoop P Q`: `f_{|x|, Q}(P)` over the bits of `|x|` below the top one (double, and add `Q`
  at a set bit), then conjugated, because `x < 0` (`conj f = f ^ (p⁶)`, and `f ^ (p⁶ + 1) ∈ Fp6`).
  A degenerate step (the identity, a vertical line) contributes `1`.
* `finalExp f = f ^ ((p¹² - 1) / r)`; `pairing P Q = finalExp (millerLoop P Q)`.
* `blsVerify msg keys sig`: the IETF BLS signature `FastAggregateVerify` of the proof-of-possession
  ciphersuite with minimal public keys (`BLS_SIG_BLS12381G2_XMD:SHA-256_SSWU_RO_POP_`): at least one
  key; every key decodes to a point of `G1` other than the identity; the signature decodes to a
  point of `G2`; the sum `apk` of the keys is not the identity (`KeyValidate` of the aggregate, as
  blst's `verify(.., pk_validate = true)`); and
  `finalExp (millerLoop apk (hashToG2 msg DST) * millerLoop (-g1) sig) = 1`, which is
  `e(apk, H(msg)) = e(g1, sig)`.
-/

namespace Dsig.Bls12381

open Lean.Grind

set_option autoImplicit false

/-- `a ∈ Fp` inside `Fp2`. -/
def Fp.toFp2 (a : Fp) : Fp2 := ⟨a, 0⟩

/-- The line of slope `l` through `(xT, yT)` on the twist, at `(xP, yP)`, times `w³`. -/
def lineAt (xT yT l : Fp2) (xP yP : Fp) : Fp12 :=
  ⟨⟨l * xT - yT, -(l * Fp.toFp2 xP), 0⟩, ⟨0, Fp.toFp2 yP, 0⟩⟩

/-- Doubling step: `T ↦ 2T` and the tangent's value at `P`. -/
def dblStep (T : Pt Fp2) (xP yP : Fp) : Pt Fp2 × Fp12 :=
  match T with
  | .inf => (.inf, 1)
  | .aff x y =>
    if y = 0 then (.inf, 1)
    else
      let l := 3 * (x * x) * Fp2.inv (2 * y)
      (Pt.add T T, lineAt x y l xP yP)

/-- Addition step: `T ↦ T + Q` and the chord's value at `P`. -/
def addStep (T Q : Pt Fp2) (xP yP : Fp) : Pt Fp2 × Fp12 :=
  match T, Q with
  | .aff x1 y1, .aff x2 y2 =>
    if x1 = x2 then (Pt.add T Q, 1)
    else
      let l := (y2 - y1) * Fp2.inv (x2 - x1)
      (Pt.add T Q, lineAt x1 y1 l xP yP)
  | _, _ => (Pt.add T Q, 1)

/-- The Miller loop over the low `n` bits of `k`, most significant first, from `(T, f)`. -/
def millerBits (Q : Pt Fp2) (xP yP : Fp) (k : Nat) : Nat → Pt Fp2 × Fp12 → Pt Fp2 × Fp12
  | 0, s => s
  | n + 1, (T, f) =>
    let (T1, l1) := dblStep T xP yP
    let f1 := f * f * l1
    let s := if (k >>> n) % 2 = 1 then
        let (T2, l2) := addStep T1 Q xP yP
        (T2, f1 * l2)
      else (T1, f1)
    millerBits Q xP yP k n s

/-- `f_{x, Q}(P)` for `x = -xAbs`, up to factors in proper subfields: the loop over `|x|` from its
second bit, then the conjugation for the sign. -/
def millerLoop (P : Pt Fp) (Q : Pt Fp2) : Fp12 :=
  match P with
  | .inf => 1
  | .aff xP yP => Quad.conj (millerBits Q xP yP xAbs (xAbs.log2) (Q, 1)).2

/-- The exponent `(p¹² - 1) / r`. -/
def hFinal : Nat := (p ^ 12 - 1) / r

#guard (p ^ 12 - 1) % r = 0

/-- The final exponentiation. -/
def finalExp (f : Fp12) : Fp12 := powBin f hFinal

/-- The reduced optimal ate pairing. -/
def pairing (P : Pt Fp) (Q : Pt Fp2) : Fp12 := finalExp (millerLoop P Q)

/-- The sum of a list of points. -/
def aggregate (keys : List (Pt Fp)) : Pt Fp := keys.foldl Pt.add .inf

/-- The proof-of-possession `FastAggregateVerify` of `sig` on `msg` under `keys` (48-byte
compressed `G1` keys, a 96-byte compressed `G2` signature). -/
def blsVerify (msg : List UInt8) (keys : List (List UInt8)) (sig : List UInt8) : Bool :=
  match keys.mapM decodeG1, decodeG2 sig with
  | some pks, some S =>
    !keys.isEmpty && pks.all (fun P => P != .inf && decide (InG1 P)) && decide (InG2 S) &&
      aggregate pks != .inf &&
      finalExp (millerLoop (aggregate pks) (hashToG2 msg dstPop) * millerLoop (Pt.neg g1) S) == 1
  | _, _ => false

end Dsig.Bls12381
