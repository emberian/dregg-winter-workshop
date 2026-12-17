import Dsig.Sidecar.Bls.Key
import Dsig.Sidecar.Eval
import Dsig.Bls12381.Vectors

/-!
# `Dsig.Sidecar.Bls.KeyWitness` — the input vectors of `Key.circuit` for an epoch's keys

`copy key` fills the 1952 input slots of one copy (`Dsig.Sidecar.Bls.Key`, layout table there)
for the 48-byte compressed key `key`; it is `none` when the key does not decode to an affine
point. `epoch keys` is one copy per key, and `table` the decoded points the copies hold at
`Key.tableSlots`, the rows a certificate's copies read (`Dsig.Sidecar.Bls.CertWitness`).

The `#guard`s show the circuit holds on the copy of the first Sepolia committee key and fails on
it with a changed key bit, and pin the bytes of the first eight committee copies. That every copy
of the whole Sepolia committee holds is checked by the emitter (`sidecar-emit`), natively.
-/

namespace Dsig.Sidecar.Bls.Key.Witness

open Dsig.Bls12381 Dsig.Bls12381.Vectors Dsig.Sidecar Dsig.Sidecar.Bls.Key
open Dsig.Sha256 (beNat)

set_option autoImplicit false

/-- Bits `0 .. n - 1` of `v` into the slots from `base`. -/
def putBits (a : Array Fp) (base n v : Nat) : Array Fp :=
  (List.range n).foldl (fun a t => a.set! (base + t) (if v.testBit t then 1 else 0)) a

def bitF (b : Bool) : Fp := if b then 1 else 0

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

/-- **One copy**: the input vector for key `key`; `none` when the key does not decode to an affine
point. -/
def copy (key : List UInt8) : Option (Array Fp) := do
  let P ← decodeG1 key
  match P with
  | .inf => none
  | .aff x y =>
    let N := beNat key
    let s := Fp.lexLarge y
    let t := if s then -y else y
    let a := (Array.replicate inSize (0 : Fp)).set! 0 1
    let a := putBits a 1 384 N
    let a := (((a.set! xS x).set! xxS (x * x)).set! yS y).set! tS t
    let a := putBits a 389 380 t.val
    let a := putLt a ltX x.val p
    let a := putLt a ltT t.val ((p + 1) / 2)
    return putSteps a x y

/-- **An epoch**: one copy per key. -/
def epoch (keys : List (List UInt8)) : Option (Array (Array Fp)) :=
  keys.foldlM (fun (a : Array (Array Fp)) k => do return a.push (← copy k)) #[]

/-- The decoded points the copies hold at `tableSlots`, one row per copy. -/
def table (vs : Array (Array Fp)) : Array (Fp × Fp) := vs.map fun a => (a[xS]!, a[yS]!)

/-- The Sepolia committee's participation bits, key `i` at bit `i % 8` of byte `i / 8`. -/
def sepoliaIncl : List Bool :=
  let bits := unhex sepoliaBits
  (List.range 512).map fun i => (bits.getD (i / 8) 0 >>> (UInt8.ofNat (i % 8))) &&& 1 = 1

/-- The Sepolia committee (`Unit` argument: evaluated when called, not at startup). -/
def sepolia (_ : Unit) : Option (Array (Array Fp)) := epoch (sepoliaKeys.map unhex)

/-- Input vectors one after another, each element in `feBytes q` little-endian bytes (the
prover's batch witness file). -/
def encodeAll {q : Nat} (vs : Array (Array (Fin q))) : ByteArray :=
  vs.foldl (fun b a => a.foldl (fun b x => putLE b (feBytes q) x.val) b) ByteArray.empty

/-- The 1,000-key measurement batch: the 512 committee keys, then the first 488 again
(`circuits/bls_keys_1000.wit`). -/
def keys1000 (_ : Unit) : Option (Array (Array Fp)) :=
  let ks := sepoliaKeys.map unhex
  epoch (ks ++ ks.take 488)

/-- The first eight committee keys (`circuits/bls_keys_sepolia8.wit`). -/
def sepolia8 : Option (Array (Array Fp)) := epoch ((sepoliaKeys.take 8).map unhex)

def key0 : List UInt8 := unhex (sepoliaKeys.headD "")

def copy0 : Option (Array Fp) := copy key0

#guard (copy0.map fun c => checksVanish circuit c) == some true
#guard (copy0.map fun c => (c[xS]!, c[yS]!)) == (match decodeG1 key0 with | some (.aff x y) => some (x, y) | _ => none)
-- a changed bit of `x` (bit 0 of the last byte): the copy's vector for the original key does
-- not satisfy the circuit with that bit flipped
#guard (copy0.map fun c => checksVanish circuit (c.set! 1 ((1 : Fp) - c[1]!))) == some false
#guard (copy0.map fun c => (encodeWitness c).size) == some (inSize * 48)
#guard (sepolia8.map fun c => c.all (checksVanish circuit)) == some true
#guard (sepolia8.map fun c => fnv1a64 (encodeAll c)) == some 18063238346064670184

end Dsig.Sidecar.Bls.Key.Witness
