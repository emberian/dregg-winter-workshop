-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Asm.Tower

/-!
# The program's read-only data

Two tables of the products of `GF(2^16)` (`Asm.Tower.tables`), and after them two maps between the bases of `GF(2^64)`: a proof's words are polynomials in `X` modulo `X^64 + X^4 + X^3 + X + 1`, and the
program's are the tower's. A map is linear, and is kept as eight tables of the images of a byte.
-/

namespace SolanaLift.Crank
open SolanaLift.Asm

set_option autoImplicit false

/-- The image of `X`, a root of the polynomial in the tower. -/
def root : Nat := 0x9b3d015ea4f228d4

/-- The images of the powers of `X`. -/
def images : Array Nat := Id.run do
  let mut out := #[1]
  for _ in [1:64] do out := out.push (Tower.mulT 6 out.back! root)
  return out

/-- The columns of the inverse of the map whose columns are `cols`, by elimination. -/
def inverse (cols : Array Nat) : Array Nat := Id.run do
  let mut rows := cols.zipIdx.map fun (x, i) => (x, 2 ^ i)
  for b in [0:64] do
    let p := ((List.range 64).find? fun i => b ≤ i && (rows[i]!).1.testBit b).getD b
    let (x, y) := rows[p]!
    rows := rows.set! p rows[b]! |>.set! b (x, y)
    for i in [0:64] do
      let (u, v) := rows[i]!
      if i != b && u.testBit b then rows := rows.set! i (u ^^^ x, v ^^^ y)
  return rows.map (·.2)

/-- The sum of the columns whose bits `x` has. -/
def apply (cols : Array Nat) (x : Nat) : Nat := (List.range 64).foldl (fun s i => if x.testBit i then s ^^^ cols[i]! else s) 0

/-- Each map is the other's inverse, and `root` is a root. -/
def mapsCheck : Bool :=
  let back := inverse images
  Tower.mulT 6 images[63]! root == (0b11011 : Nat).fold (fun i _ s => if (0b11011 : Nat).testBit i then s ^^^ images[i]! else s) 0 &&
  (List.range 64).all fun i => apply back images[i]! == 2 ^ i && apply images back[i]! == 2 ^ i

/-- The eight tables of a map, a word an entry. -/
def mapBytes (cols : Array Nat) : ByteArray := Id.run do
  let mut out := ByteArray.emptyWithCapacity 16384
  for i in [0:8] do
    for v in [0:256] do
      let x := (List.range 8).foldl (fun s b => if v.testBit b then s ^^^ cols[8 * i + b]! else s) 0
      for j in [0:8] do out := out.push (UInt8.ofNat (x >>> (8 * j)))
  return out

/-- Where the two maps are. -/
def toTower : Nat := 401376
def fromTower : Nat := toTower + 16384

def tables : ByteArray := Tower.tables ++ mapBytes images ++ mapBytes (inverse images)

end SolanaLift.Crank
