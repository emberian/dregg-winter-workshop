import Dsig.Sidecar.Weierstrass
import Dsig.Sidecar.Eval

/-!
# `Dsig.Sidecar.WeierstrassWitness` — the input vector of `Weierstrass.circuit I` for a signature

`witness I Q e r s y` fills the `inSize I` input slots following the layout of `Dsig.Sidecar.Weierstrass`
from the key `Q`, digest `e`, signature `(r, s)` and the ordinate `y` of `R = (r, y)`: the bits,
the packed field elements and inverses, the table `tableOf` and the accumulators of `ladder`
over `msbBits`, both in the curve's complete formulas, and the less-than witnesses. Each curve's
witness module picks `y` (`Dsig.Sidecar.Secp256k1Witness` by the parity `v`,
`Dsig.Sidecar.P256Witness` by the ladder ending at `Z = 0`) and checks the circuit on real
signatures with `checksVanish`.
-/

namespace Dsig.Sidecar.Weierstrass

open Dsig.Curves.Weierstrass

set_option autoImplicit false

variable {p : Nat} [NeZero p]

/-- Bits `0 .. n - 1` of `v` into the slots from `base`. -/
def putBits (a : Array (Fin p)) (base n v : Nat) : Array (Fin p) :=
  (List.range n).foldl (fun a t => a.set! (base + t) (if v.testBit t then 1 else 0)) a

/-- Bit `t` of `v` into slot `l[t]`. -/
def putList (a : Array (Fin p)) (l : List Nat) (v : Nat) : Array (Fin p) :=
  (List.range l.length).foldl (fun a t => a.set! (l.getD t 0) (if v.testBit t then 1 else 0)) a

def putPt (a : Array (Fin p)) (l : List Nat) (P : P3 p) : Array (Fin p) :=
  ((a.set! (l.getD 0 0) P.X).set! (l.getD 1 0) P.Y).set! (l.getD 2 0) P.Z

/-- `x⁻¹` in `F_p` by Fermat. -/
def finv (x : Nat) : Fin p := Fin.ofNat p (Nat.powMod x (p - 2) p)

/-- The ladder accumulators `A_0 .. A_128`, two bit positions apart, into their slots. -/
def putLadder (I : Inst p) (a : Array (Fin p)) (T : Tbl p) (bits : List (Bool × Bool × Bool)) : Array (Fin p) :=
  ((List.range 129).foldl (fun (st : Array (Fin p) × P3 p) c =>
    (putPt st.1 (acc I c) st.2, ladder I.F T st.2 ((bits.drop (2 * c)).take 2))) (a, O)).1

/-- **The input vector** for key `Q`, digest `e`, signature `(r, s)` and `R = (r, y)`: the bits of
`Q`, `e`, `r`, `s` (and of `y` outside the compact mode), the field elements, the table, the
accumulators (and the less-than witnesses outside the compact mode). -/
def witness (I : Inst p) (Q : Nat × Nat) (e r s y : Nat) : Array (Fin p) :=
  let T := tableOf I.F (aff (I.C.gx, I.C.gy)) (aff Q) (neg (aff (r, y)))
  let a := (Array.replicate (inSize I) (0 : Fin p)).set! 0 1
  let a := putBits a 1 256 Q.1
  let a := putBits a 257 256 Q.2
  let a := putBits a 513 256 e
  let a := putBits a I.rBase 256 r
  let a := putBits a I.sBase 256 s
  let a := if I.compact then a else putList a (yBits I) y
  let a := (((a.set! (xQ I) (Fin.ofNat p Q.1)).set! (yQ I) (Fin.ofNat p Q.2) |>.set! (rF I) (Fin.ofNat p r)).set!
    (sF I) (Fin.ofNat p s) |>.set! (yR I) (Fin.ofNat p y))
  let a := (a.set! (rInv I) (finv r)).set! (sInv I) (finv s)
  let a := putPt (putPt (putPt (putPt a (t3s I) T.t3) (t5s I) T.t5) (t6s I) T.t6) (t7s I) T.t7
  let a := putLadder I a T (msbBits e r s)
  if I.compact then a
  else
    let a := putLt a (ltQx I) Q.1 p
    let a := putLt a (ltQy I) Q.2 p
    let a := putLt a (ltY I) y p
    let a := putLt a (ltR I) r I.C.n
    putLt a (ltS I) s I.C.n

end Dsig.Sidecar.Weierstrass
