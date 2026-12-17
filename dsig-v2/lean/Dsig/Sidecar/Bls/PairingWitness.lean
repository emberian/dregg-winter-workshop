import Dsig.Sidecar.Bls.PairingCircuit
import Dsig.Sidecar.Eval
import Dsig.Bls12381.Vectors

/-!
# `Dsig.Sidecar.Bls.PairingWitness` — the input vector of the pairing circuit

`witness sig apk H` fills the input slots of `PairingCircuit.circuit` following its layout:
the public bits (signature, `H`, `apk`), the packed field slots, every Miller step (slopes,
inverse witnesses, doubled and added points, line products, the accumulator's intermediate
products) and the residue part (`c, c', W` from `Dsig.Bls12381.residueWitness` of the Miller-loop
product, then the square-and-multiply chain of `c ^ |x|`).

On the Sepolia sync-committee aggregate (`Dsig.Bls12381.Vectors`) the circuit's checks all vanish
(`#guard`), so `core_sound`'s hypothesis is met by a real signature; with `H` taken for another
message they do not.
-/

namespace Dsig.Sidecar.Bls.PairingWitness

open Dsig.Bls12381 Dsig.Sidecar Dsig.Sidecar.Bls Dsig.Sidecar.Bls.PairingCircuit

set_option autoImplicit false

/-- Bits `0 .. n - 1` of `v` into slots `base ..`. -/
def putBits (a : Array Fp) (base n v : Nat) : Array Fp :=
  (List.range n).foldl (fun a t => a.set! (base + t) (if v.testBit t then 1 else 0)) a

def put2 (a : Array Fp) (s : Nat) (x : Fp2) : Array Fp := (a.set! s x.c0).set! (s + 1) x.c1

def put6 (a : Array Fp) (s : Nat) (x : Fp6) : Array Fp := put2 (put2 (put2 a s x.c0) (s + 2) x.c1) (s + 4) x.c2

def put12 (a : Array Fp) (s : Nat) (x : Fp12) : Array Fp := put6 (put6 a s x.c0) (s + 6) x.c1

def putPt (a : Array Fp) (s : Nat) (x y : Fp2) : Array Fp := put2 (put2 a s x) (s + 2) y

/-- A doubling witness of `(x, y)` at `P = (xP, _)`: slope, inverse, result, `u`, `v`. -/
structure LwVal where
  l : Fp2
  i : Fp2
  x3 : Fp2
  y3 : Fp2
  u : Fp2
  v : Fp2

def putLw (a : Array Fp) (b : Nat) (w : LwVal) : Array Fp :=
  put2 (put2 (putPt (put2 (put2 a b w.l) (b + 2) w.i) (b + 4) w.x3 w.y3) (b + 8) w.u) (b + 10) w.v

def dblVal (x y : Fp2) (xP : Fp) : LwVal :=
  let i := Fp2.inv (y + y)
  let l := (x * x + x * x + x * x) * i
  let x3 := l * l - x - x
  ⟨l, i, x3, l * (x - x3) - y, l * x, Quad.ι xP * l⟩

def addVal (x1 y1 x2 y2 : Fp2) (xP : Fp) : LwVal :=
  let i := Fp2.inv (x2 - x1)
  let l := (y2 - y1) * i
  let x3 := l * l - x1 - x2
  ⟨l, i, x3, l * (x1 - x3) - y1, l * x1, Quad.ι xP * l⟩

/-- Fill Miller step `t` from points `TA = (xa, ya)`, `TB = (xb, yb)` and accumulator `F`;
returns the filled array and the next points and accumulator. -/
def millerStep (a : Array Fp) (t : Nat) (QA QB : Fp2 × Fp2) (xA yA : Fp)
    (st : Fp2 × Fp2 × Fp2 × Fp2 × Fp12) : Array Fp × (Fp2 × Fp2 × Fp2 × Fp2 × Fp12) :=
  let (xa, ya, xb, yb, F) := st
  let b := blk t
  let dA := dblVal xa ya xA
  let dB := dblVal xb yb g1x
  let Sq := F * F
  let G := Sq * lineAt xa ya dA.l xA yA
  let Fm := G * lineAt xb yb dB.l g1x (-g1y)
  let a := put12 (put12 (put12 (putLw (putLw a b dA) (b + 12) dB) (b + 24) Sq) (b + 36) G) (b + 48) Fm
  if bitAt t then
    let aA := addVal dA.x3 dA.y3 QA.1 QA.2 xA
    let aB := addVal dB.x3 dB.y3 QB.1 QB.2 g1x
    let G2 := Fm * lineAt dA.x3 dA.y3 aA.l xA yA
    let F2 := G2 * lineAt dB.x3 dB.y3 aB.l g1x (-g1y)
    let a := put12 (put12 (putLw (putLw a (b + 60) aA) (b + 72) aB) (b + 84) G2) (b + 96) F2
    (a, (aA.x3, aA.y3, aB.x3, aB.y3, F2))
  else (a, (dA.x3, dA.y3, dB.x3, dB.y3, Fm))

/-- **The input vector** for signature bytes `sig`, aggregate key `(ax, ay)`, hash point
`H = (hx, hy)` and signature point `S = (sx, sy)`. -/
def core (sig : List UInt8) (ax ay : Fp) (hx hy sx sy : Fp2) : Array Fp :=
  let a := (Array.replicate inSize (0 : Fp)).set! 0 1
  let a := putBits a 1 768 (Dsig.Sha256.beNat sig)
  let a := putBits (putBits (putBits (putBits a 769 381 hx.c0.val) (769 + 381) 381 hx.c1.val)
    (769 + 762) 381 hy.c0.val) (769 + 1143) 381 hy.c1.val
  let a := putBits (putBits a 2293 381 ax.val) (2293 + 381) 381 ay.val
  let a := putPt a hF hx hy
  let a := (a.set! apkX ax).set! apkY ay
  let a := putPt a sF sx sy
  let (a, st) := (List.range 63).foldl (fun (acc : Array Fp × (Fp2 × Fp2 × Fp2 × Fp2 × Fp12)) t =>
    millerStep acc.1 t (hx, hy) (sx, sy) ax ay acc.2) (a, (hx, hy, sx, sy, 1))
  let f := Quad.conj st.2.2.2.2
  let (c, c', W) := residueWitness f
  let a := put6 (put12 (put12 a resBase c) (resBase + 12) c') (resBase + 24) W
  let (a, _) := (List.range 63).foldl (fun (acc : Array Fp × Fp12) t =>
    let sq := acc.2 * acc.2
    let a := put12 acc.1 (pb t) sq
    if bitAt t then (put12 a (pb t + 12) (sq * c), sq * c) else (a, sq)) (a, c)
  a

/-- **The input vector**: the core, then the signature's decoding and subgroup check
(`Sig.fill`, which also writes `S` from the signature bytes); `none` when `sig` does not decode
to an affine point. -/
def witness (sig : List UInt8) (ax ay : Fp) (hx hy : Fp2) : Option (Array Fp) :=
  match decodeG2 sig with
  | some (.aff sx sy) => Sig.fill sigL sig (core sig ax ay hx hy sx sy)
  | _ => none

/-! ## The Sepolia aggregate -/

open Dsig.Bls12381.Vectors in
/-- The Sepolia aggregate's input vector: the participants' aggregate key, the hash of the
signing root, and the decoded signature. -/
def sepolia : Option (Array Fp) :=
  match participants.mapM decodeG1, decodeG2 (unhex sepoliaSignature), hashToG2 signingRoot dstPop with
  | some pks, some (.aff _ _), .aff hx hy =>
    match aggregate pks with
    | .aff ax ay => witness (unhex sepoliaSignature) ax ay hx hy
    | .inf => none
  | _, _, _ => none

open Dsig.Bls12381.Vectors in
/-- The same with `H` hashed from the signing root with one bit flipped. -/
def sepoliaOtherMsg : Option (Array Fp) :=
  match participants.mapM decodeG1, decodeG2 (unhex sepoliaSignature),
      hashToG2 (flip signingRoot 0 0) dstPop with
  | some pks, some (.aff _ _), .aff hx hy =>
    match aggregate pks with
    | .aff ax ay => witness (unhex sepoliaSignature) ax ay hx hy
    | .inf => none
  | _, _, _ => none

#guard (sepolia.map (checksVanish circuit)) == some true
#guard (sepoliaOtherMsg.map (checksVanish circuit)) == some false
#guard (sepolia.map fun a => (encodeWitness a).size) == some (inSize * 48)
#guard (sepolia.map fun a => fnv1a64 (encodeWitness a)) == some 9194008125950691387

end Dsig.Sidecar.Bls.PairingWitness
