import Dsig.Sidecar.Ed25519Key
import Dsig.Sidecar.Ed25519Run

/-!
# `Dsig.Sidecar.Ed25519BatchRun` — run orders of the Ed25519 batch's two copy circuits

`sigOrder lam` computes a copy of `Ed25519Sig.circuit lam` and `keyOrder` a copy of
`Ed25519Key.circuit` (`Run.Step`s, as `Dsig.Sidecar.Ed25519Run` does for the per-signature
circuit), from starting slots the prover supplies:

* both circuits: slot `0`, slots `1 .. 1024` (the rows' encodings and the `k` region), the ladder
  scalars' bits (`zS lam r`), each row's `R' = [8⁻¹] R` (`xP`, `yP`, a scalar multiple no field
  program computes), and the chain's `x_in, y_in, x_out, y_out`;
* the key circuit also: per key `j` the eight `C_{j,ab}` and the bits of carries `1 .. 4`
  (`kb j .. kb j + 331`); its `k` region holds the bits of `q` and of carry `0`.

The steps then write `y` from its bits, `x` by RFC 8032's square root and its bits, `x y`, `[8] R'`,
`X([8] R)` and its inverse, `R_a + R_b`, `Q_0 = O`, every ladder segment, and in the key circuit the
packed `q_t`, carries and `r_m`. `stepsOk` and `knownAfter` are checked by `#guard`; that running
an order reproduces every satisfying input (the analogue of `Ed25519Run.run_eq`) is not proved
here.
-/

namespace Dsig.Sidecar.Ed25519BatchRun

open Dsig.Curves Dsig.Curves.Fp25519 Dsig.Curves.FieldProg Dsig.Curves.Edwards
open Dsig.Sidecar.Run Dsig.Sidecar.Ed25519Run
open Dsig.Sidecar.Ed25519Sig

set_option autoImplicit false

variable (lam : Nat)

/-- Row `r`: `y_R`, `x_R` and its bits, `x_R y_R`, `[8] R'`, `X([8] R)` and its inverse. -/
def rowSteps (r : Nat) : List (Step p) :=
  [.lin (linOf (pack (q := p) ((rEnc r).take 255) (yR lam r))) (yR lam r) (-1),
    .hint (.edX dNat sqrtM1) [yR lam r, 256 + 256 * r] [xR lam r],
    .hint (.bits 255) [xR lam r] (xBits lam r),
    progOf (tmul (xR lam r) (yR lam r) (tR lam r)),
    progOf (eightPt lam r),
    progOf (Ed25519.eight (xR lam r) (yR lam r) (s8 lam r)),
    .hint .inv [s8 lam r] [sinv lam r]]

/-- Both rows, `R_a + R_b`, `Q_0 = O` and the ladder's segments. -/
def pairSteps : List (Step p) :=
  rowSteps lam 0 ++ rowSteps lam 1 ++ [progOf (sumG lam)] ++
    [.lin [(ab lam, 1)] (ab lam) 1, .lin [(ab lam + 1, 1), (0, -1)] (ab lam + 1) 1,
      .lin [(ab lam + 2, 1), (0, -1)] (ab lam + 2) 1] ++
    (List.range (half lam)).map (fun c => progOf (seg lam c))

/-- The pair copy's starting slots. -/
def pairStart : List Nat :=
  List.range (1025 + 2 * lam) ++ [xP lam 0, yP lam 0, xP lam 1, yP lam 1, xin lam, yin lam, xout lam, yout lam]

def sigOrder : List (Step p) := pairSteps lam

def sigArtifact : ByteArray := Run.encode (bit lam) (inSize lam) (pairStart lam) (sigOrder lam)

open Ed25519Key in
/-- Key `j`'s packings: `q_t`, the carries, `r_m`. -/
def keySteps (j : Nat) : List (Step p) :=
  (List.range 3).map (fun t => .lin (linOf (pack (q := p) (qPart j t) (qF j t))) (qF j t) (-1)) ++
    (List.range 5).map (fun m => .lin (linOf (pack (q := p) (kapB j m) (kapF j m))) (kapF j m) (-1)) ++
    (List.range 4).map (fun m => .lin (linOf (pack (q := p) (rPart j m) (rF j m))) (rF j m) (-1))

open Ed25519Key in
def keyStart : List Nat := pairStart 254 ++ Ed25519.slots (kb 0) 332 ++ Ed25519.slots (kb 1) 332

def keyOrder : List (Step p) := pairSteps 254 ++ keySteps 0 ++ keySteps 1

def keyArtifact : ByteArray :=
  Run.encode (bit 254) (inSize 254 + 688) keyStart keyOrder

/-- The starting slots as a bit mask. -/
def mask (l : List Nat) : Nat := insAll 0 l

#guard stepsOk (mask (pairStart 128)) (sigOrder 128)
#guard knownAfter (mask (pairStart 128)) (sigOrder 128) == 2 ^ inSize 128 - 1
#guard stepsOk (mask (pairStart 80)) (sigOrder 80)
#guard knownAfter (mask (pairStart 80)) (sigOrder 80) == 2 ^ inSize 80 - 1
#guard stepsOk (mask keyStart) keyOrder
#guard knownAfter (mask keyStart) keyOrder == 2 ^ (inSize 254 + 688) - 1

end Dsig.Sidecar.Ed25519BatchRun
