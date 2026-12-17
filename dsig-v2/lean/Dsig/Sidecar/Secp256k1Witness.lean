import Dsig.Sidecar.Secp256k1
import Dsig.Sidecar.Eval

/-!
# `Dsig.Sidecar.Secp256k1Witness` — the input vector of `Secp256k1.circuit` for a signature

`witness Q e r s v` fills the 3228 input slots of `Secp256k1.circuit` following the layout in
`Dsig.Sidecar.Secp256k1`, with the formulas of `Dsig.Curves.Secp256k1` (`liftX` for `y_R`,
`tableOf`, `ladder` over `msbBits`). The `#guard`s show the circuit holds on the vector of
EIP-155's example transaction (the hypothesis of `secp256k1Sidecar_sound` is satisfiable on a
real signature) and fails on the vector of the same signature with a changed digest bit, and pin
the bytes `lake exe sidecar-emit` writes (`circuits/secp256k1_eip155.wit`).
-/

namespace Dsig.Sidecar.Secp256k1.Witness

open Dsig.Curves.Secp256k1 Dsig.Emit.P256

set_option autoImplicit false

def ofN (x : Nat) : K := Fin.ofNat p x

/-- Bits `0 .. n - 1` of `v` into the slots from `base`. -/
def putBits (a : Array K) (base n v : Nat) : Array K :=
  (List.range n).foldl (fun a t => a.set! (base + t) (if v.testBit t then 1 else 0)) a

/-- `v < c`: the bits of `c - 1 - v` and the carry of the low halves. -/
def putLt (a : Array K) (z : LtWit) (v c : Nat) : Array K :=
  let zv := c - 1 - v
  let a := putBits a z.base z.width zv
  a.set! z.carry (ofN ((v % 2 ^ 128 + zv % 2 ^ 128) / 2 ^ 128))

def putPt (a : Array K) (l : List Nat) (P : P3) : Array K :=
  ((a.set! (l.getD 0 0) P.X).set! (l.getD 1 0) P.Y).set! (l.getD 2 0) P.Z

def finv (x : Nat) : K := ofN (Nat.powMod x (p - 2) p)

/-- **The input vector** for key `Q`, digest `e`, signature `(r, s)` and parity `v`, or `none`
if `r` is not the abscissa of a point of parity `v`. -/
def witness (Q : Nat × Nat) (e r s v : Nat) : Option (Array K) := do
  let (_, y) ← liftX r v
  let T := tableOf (aff (gx, gy)) (aff Q) (neg (aff (r, y)))
  let a := (Array.replicate inSize (0 : K)).set! 0 1
  let a := putBits a 1 256 Q.1
  let a := putBits a 257 256 Q.2
  let a := putBits a 513 256 e
  let a := putBits a 769 1 y
  let a := putBits a 770 256 r
  let a := putBits a 1026 256 s
  let a := putBits a 1282 255 (y / 2)
  let a := (((a.set! xQ (ofN Q.1)).set! yQ (ofN Q.2) |>.set! rF (ofN r)).set! sF (ofN s) |>.set! yR (ofN y))
  let a := (a.set! rInv (finv r)).set! sInv (finv s)
  let a := putPt (putPt (putPt (putPt a t3s T.t3) t5s T.t5) t6s T.t6) t7s T.t7
  let bits := msbBits e r s
  let (a, _) := (List.range 129).foldl (fun (st : Array K × P3) c =>
    (putPt st.1 (acc c) st.2, ladder T st.2 ((bits.drop (2 * c)).take 2))) (a, O)
  let a := putLt a ltQx Q.1 p
  let a := putLt a ltQy Q.2 p
  let a := putLt a ltY y p
  let a := putLt a ltR r n
  let a := putLt a ltS s n
  return a

/-- EIP-155's example: `Q = d G`, the signing hash, `r`, `s` and `v = 37 - 35 - 2 = 0`. -/
def eip155 : Option (Array K) := witness eip155Q eip155E eip155R eip155S eip155V

#guard (eip155.map (checksVanish circuit)) == some true
#guard ((witness eip155Q (eip155E ^^^ 1) eip155R eip155S eip155V).map (checksVanish circuit)) == some false
#guard (eip155.map fun a => (encodeWitness a).size) == some (inSize * 32)
#guard (eip155.map fun a => fnv1a64 (encodeWitness a)) == some 6017630858908488066

end Dsig.Sidecar.Secp256k1.Witness
