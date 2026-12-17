import Dsig.Sidecar.Bls.Cert
import Dsig.Sidecar.Bls.KeyWitness

/-!
# `Dsig.Sidecar.Bls.CertWitness` — the input vectors of `Cert.circuit` for a certificate

`row (x, y) b S` fills the 22 input slots of one copy (`Dsig.Sidecar.Bls.Cert`, layout table
there) for a table row's point `(x, y)`, its inclusion bit `b` and the running sum in `S`, and
returns the running sum out. `chain rows bits` runs the copies one after another from the
identity, each copy's sum in the previous copy's sum out, as the certificate's chain pin
requires; `rows` is an epoch's decoded table (`Key.Witness.table`).

The `#guard`s show the circuit holds on the first eight Sepolia committee rows with their
participation bits, that the chain ends at the aggregate of the included keys, and pin the
copies' bytes.
-/

namespace Dsig.Sidecar.Bls.Cert.Witness

open Dsig.Bls12381 Dsig.Bls12381.Vectors Dsig.Sidecar Dsig.Sidecar.Bls.Cert
open Dsig.Sidecar.Bls.Key.Witness (bitF inv0 epoch table sepoliaIncl encodeAll)

set_option autoImplicit false

/-- A running sum as `(f, X, Y)`. -/
def repOf : Pt Fp → Fp × Fp × Fp
  | .inf => (1, 0, 0)
  | .aff X Y => (0, X, Y)

/-- **One row**: the input vector for the point `(x, y)`, inclusion bit `b` and running sum in
`S`, and the running sum out. -/
def row (xy : Fp × Fp) (b : Bool) (S : Pt Fp) : Array Fp × Pt Fp :=
  let (x, y) := xy
  let (fI, X, Y) := repOf S
  -- the case of `S + (x, y)`
  let cn := decide (fI = 0 ∧ X = x ∧ Y + y = 0)
  let tg := decide (fI = 0 ∧ X = x ∧ Y = y)
  let ch := decide (fI = 0 ∧ X ≠ x)
  let d := bitF ch * (x - X) + bitF tg * (y + y)
  let n := bitF ch * (y - Y) + bitF tg * (3 * (x * x))
  let i := inv0 d
  let l := n * i
  let x3 := l * l - X - x
  let y3 := l * (X - x3) - Y
  let sX := fI * x + (bitF ch + bitF tg) * x3
  let sY := fI * y + (bitF ch + bitF tg) * y3
  let (fO, xO, yO) := if b then (bitF cn, sX, sY) else (fI, X, Y)
  let a := (Array.replicate inSize (0 : Fp)).set! 0 1
  let a := a.set! incl (bitF b)
  let a := (((((a.set! fIn fI).set! xIn X).set! yIn Y).set! fOut fO).set! xOut xO).set! yOut yO
  let a := ((a.set! xS x).set! yS y).set! xxS (x * x)
  let a := (((a.set! cCh (bitF ch)).set! cTg (bitF tg)).set! cCn (bitF cn)).set! dS d
  let a := (((a.set! nS n).set! lS l).set! iS i).set! x3S x3
  let a := ((a.set! y3S y3).set! uX sX).set! uY sY
  (a, if fO = 1 then .inf else .aff xO yO)

/-- **A certificate's copies** from the identity, each copy's sum in the previous copy's sum out;
the input vectors and the last sum out. -/
def chain (rows : Array (Fp × Fp)) (bits : List Bool) : Array (Array Fp) × Pt Fp :=
  (rows.toList.zip bits).foldl (fun (st : Array (Array Fp) × Pt Fp) (xy, b) =>
    let (a, S) := row xy b st.2
    (st.1.push a, S)) (#[], .inf)

/-- The first eight Sepolia committee rows with their participation bits. -/
def sepolia8 : Option (Array (Array Fp) × Pt Fp) :=
  (epoch ((sepoliaKeys.take 8).map unhex)).map fun vs => chain (table vs) (sepoliaIncl.take 8)

#guard (sepolia8.map fun c => c.1.all (checksVanish circuit)) == some true
#guard (sepolia8.map fun c => c.2) ==
  ((((sepoliaKeys.take 8).map unhex).zip (sepoliaIncl.take 8)).filter (·.2) |>.mapM (decodeG1 ·.1)).map aggregate
#guard (sepolia8.map fun c => fnv1a64 (encodeAll c.1)) == some 2456188168041464808

end Dsig.Sidecar.Bls.Cert.Witness
