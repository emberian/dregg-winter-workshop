import Dsig.Sidecar.Bls.Key
import Dsig.Sidecar.Eval
import Dsig.Bls12381.Vectors

/-!
# `Dsig.Sidecar.Bls.KeyWitness` — the input vectors of `Key.circuit` for a chain of keys

`copy key b S` fills the 1970 input slots of one copy (`Dsig.Sidecar.Bls.Key`, layout table
there) for the 48-byte compressed key `key`, inclusion bit `b` and running sum in `S`, and
returns the running sum out; it is `none` when the key does not decode to an affine point.
`chain keys bits` runs the copies one after another from the identity, each copy's sum in the
previous copy's sum out, as the batch's chain pin requires.

The `#guard`s show the circuit holds on the copy of the first Sepolia committee key, from the
identity, and on the next copy chained from it, and fails on the first copy with a changed key
bit; they pin the bytes of the first eight chained committee copies. That every copy of the whole
Sepolia committee (`sepoliaKeys` with `sepoliaBits`) holds and that the chain ends at the
aggregate of the participants' keys is checked by the emitter (`sidecar-emit`), natively.
-/

namespace Dsig.Sidecar.Bls.Key.Witness

open Dsig.Bls12381 Dsig.Bls12381.Vectors Dsig.Sidecar Dsig.Sidecar.Bls.Key
open Dsig.Sha256 (beNat)

set_option autoImplicit false

/-- Bits `0 .. n - 1` of `v` into the slots from `base`. -/
def putBits (a : Array Fp) (base n v : Nat) : Array Fp :=
  (List.range n).foldl (fun a t => a.set! (base + t) (if v.testBit t then 1 else 0)) a

def bitF (b : Bool) : Fp := if b then 1 else 0

/-- A running sum as `(f, X, Y)`. -/
def repOf : Pt Fp → Fp × Fp × Fp
  | .inf => (1, 0, 0)
  | .aff X Y => (0, X, Y)

/-- `a⁻¹`, `0` at `0`. -/
def inv0 (a : Fp) : Fp := if a = 0 then 0 else Fp.inv a

/-- The steps of the two ladders by `xAbs`: per step `j`, the doubling's slope, `x`, `y`, and
on a set bit the addition's slope, inverse, `x`, `y`, adding the ladder's start (`P`, then
`[xAbs] P` from step 63). -/
def putSteps (a : Array Fp) (x y : Fp) : Array Fp :=
  ((List.range nSteps).foldl (fun (st : Array Fp × Nat × Fp × Fp × Fp × Fp) j =>
    let (a, b, xq, yq, xb, yb) := st
    let (xb, yb) := if j = ladder then (xq, yq) else (xb, yb)
    let l := 3 * (xq * xq) * inv0 (yq + yq)
    let xd := l * l - xq - xq
    let yd := l * (xq - xd) - yq
    let a := ((a.set! b l).set! (b + 1) xd).set! (b + 2) yd
    if zb j then
      let i := inv0 (xb - xd)
      let l := (yb - yd) * i
      let x3 := l * l - xd - xb
      let y3 := l * (xd - x3) - yd
      ((((a.set! (b + 3) l).set! (b + 4) i).set! (b + 5) x3).set! (b + 6) y3, b + 7, x3, y3, xb, yb)
    else (a, b + 3, xd, yd, xb, yb)) (a, stepBase 0, x, y, x, y)).1

/-- **One copy**: the input vector for key `key`, inclusion bit `b` and running sum in `S`, and
the running sum out; `none` when the key does not decode to an affine point. -/
def copy (key : List UInt8) (b : Bool) (S : Pt Fp) : Option (Array Fp × Pt Fp) := do
  let P ← decodeG1 key
  match P with
  | .inf => none
  | .aff x y =>
    let N := beNat key
    let s := Fp.lexLarge y
    let t := if s then -y else y
    let (fI, X, Y) := repOf S
    -- the case of `S + P`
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
    let a := putBits a 1 384 N
    let a := a.set! incl (bitF b)
    let a := (((((a.set! fIn fI).set! xIn X).set! yIn Y).set! fOut fO).set! xOut xO).set! yOut yO
    let a := (((a.set! xS x).set! xxS (x * x)).set! yS y).set! tS t
    let a := (((a.set! cCh (bitF ch)).set! cTg (bitF tg)).set! cCn (bitF cn)).set! dS d
    let a := (((a.set! nS n).set! lS l).set! iS i).set! x3S x3
    let a := ((a.set! y3S y3).set! uX sX).set! uY sY
    let a := putBits a 407 380 t.val
    let a := putLt a ltX x.val p
    let a := putLt a ltT t.val ((p + 1) / 2)
    let a := putSteps a x y
    return (a, if fO = 1 then .inf else .aff xO yO)

/-- **A chain of copies** from the identity, each copy's sum in the previous copy's sum out; the
input vectors and the last sum out. -/
def chain (keys : List (List UInt8)) (bits : List Bool) : Option (Array (Array Fp) × Pt Fp) :=
  (keys.zip bits).foldlM (fun (st : Array (Array Fp) × Pt Fp) (k, b) => do
    let (a, S) ← copy k b st.2
    return (st.1.push a, S)) (#[], .inf)

/-- The Sepolia committee's participation bits, key `i` at bit `i % 8` of byte `i / 8`. -/
def sepoliaIncl : List Bool :=
  let bits := unhex sepoliaBits
  (List.range 512).map fun i => (bits.getD (i / 8) 0 >>> (UInt8.ofNat (i % 8))) &&& 1 = 1

/-- The Sepolia committee, chained (`Unit` argument: evaluated when called, not at startup). -/
def sepolia (_ : Unit) : Option (Array (Array Fp) × Pt Fp) := chain (sepoliaKeys.map unhex) sepoliaIncl

/-- Input vectors one after another, each element in `feBytes q` little-endian bytes (the
prover's batch witness file). -/
def encodeAll {q : Nat} (vs : Array (Array (Fin q))) : ByteArray :=
  vs.foldl (fun b a => a.foldl (fun b x => putLE b (feBytes q) x.val) b) ByteArray.empty

/-- The 1,000-key measurement batch: the 512 committee keys, then the first 488 again, every
inclusion bit one, chained from the identity (`circuits/bls_keys_1000.wit`). -/
def keys1000 (_ : Unit) : Option (Array (Array Fp) × Pt Fp) :=
  let ks := sepoliaKeys.map unhex
  chain (ks ++ ks.take 488) (List.replicate 1000 true)

/-- The first eight committee keys, chained (`circuits/bls_keys_sepolia8.wit`). -/
def sepolia8 : Option (Array (Array Fp) × Pt Fp) :=
  chain ((sepoliaKeys.take 8).map unhex) (sepoliaIncl.take 8)

def key0 : List UInt8 := unhex (sepoliaKeys.headD "")
def key1 : List UInt8 := unhex (sepoliaKeys.getD 1 "")

def copy0 : Option (Array Fp × Pt Fp) := copy key0 true .inf
def copy1 : Option (Array Fp × Pt Fp) := copy0.bind fun c => copy key1 true c.2

#guard (copy0.map fun c => checksVanish circuit c.1) == some true
#guard (copy1.map fun c => checksVanish circuit c.1) == some true
#guard (copy1.map fun c => c.2) == (do let P ← decodeG1 key0; let Q ← decodeG1 key1; pure (Pt.add P Q))
-- a changed bit of `x` (bit 0 of the last byte): the copy's vector for the original key does
-- not satisfy the circuit with that bit flipped
#guard (copy0.map fun c => checksVanish circuit (c.1.set! 1 ((1 : Fp) - c.1[1]!))) == some false
#guard (copy0.map fun c => (encodeWitness c.1).size) == some (inSize * 48)
#guard (sepolia8.map fun c => c.1.all (checksVanish circuit)) == some true
#guard (sepolia8.map fun c => fnv1a64 (encodeAll c.1)) == some 14753369942374909262

end Dsig.Sidecar.Bls.Key.Witness
