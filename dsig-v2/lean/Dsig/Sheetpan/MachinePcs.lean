import Dsig.Sheetpan.Gen
import Dsig.Spine.BinPcsVerify

/-!
# Common128 Machine opening at Cycle Base

The first piece transposes the 64 tape triples and evaluates the column
polynomials and the ring-switch weight in lanes 192 through 255. It also
forms eight coordinates and one expected value for each of the 45 path
outputs. The second piece evaluates the final polynomial on those lanes'
coordinates. Both pieces use the same segment as the scalar arithmetic.

Every parameter after the phase selector is a slot address. In phase zero
they are alpha, three dual factors, fifteen rotated point coordinates,
fifteen sum-check challenges (all triples), then the twelve position bits
and three symbol limbs at query zero. Phase one takes the first packing
slot, the first evaluation lane, then the 129 message triples in order.
-/

namespace Dsig.Sheetpan.MachinePcs

open Gen
open Dsig.BinField (GF2_64)
open Dsig.Spine.BinPcsVerify (twBases)

set_option autoImplicit false

-- Bound the nesting of SPG1 concatenations even for the long column region.
private def balanced {α : Type} : Nat → List α → Many α
  | 0, xs => xs.foldr (fun x t => .app (.one x) t) .nil
  | _ + 1, [] => .nil
  | _ + 1, [x] => .one x
  | n + 1, xs =>
    let k := xs.length / 2
    .app (balanced n (xs.take k)) (balanced n (xs.drop k))

private def items {α : Type} (xs : List α) : Many α := balanced xs.length xs

-- Each pair of tape lanes uses sixteen slots. The parity links lift its
-- three words at offsets 0, 8, 16 to adjacent words of a 4096-word lane.
private def liftLanes (parity : Ex) : TItem := .link {
  srcSeg := 0, srcBase := 24 * parity, srcStride := 7
  dstSeg := 0, dstBase := (192 + parity) * 4096, dstStride := 13
  count := 32, pairs := items [(0, 0), (8, 1), (16, 2)], copy := false }

private def butterfly (k sh : Nat) : Many TWRow :=
  let j := Ex.lit (16 * k) + .var 0
  let d := j + 8
  let out := j + 16
  let right : TWTerm := { word := j, lane := .shift 32 0 }
  let srl := Ex.lit (2 + 256 * sh)
  let sll := Ex.lit (1 + 256 * sh)
  let mask := Ex.lit ((2^64 - 1) / (2^sh + 1))
  -- Canonical word order is by word, shift operation, then lane reference.
  .range 3 (items [
    { start := 192, count := 32, a := { terms := items [right, { word := j, op := srl }] },
      b := { const := mask }, c := { terms := .one { word := d } } },
    { start := 192, count := 32, c := { terms := items [
      { word := j }, { word := d, op := sll }, { word := out, lane := .child 0 192 }] } },
    { start := 192, count := 32, c := { terms := items [
      right, { word := d }, { word := out, lane := .child 1 192 }] } }])

private def transpose : TItem := .word {
  seg := 0, laneVars := 8, wordVars := 12
  rows := [32,16,8,4,2,1].zipIdx.foldr (fun (sh,k) t => .app (butterfly k sh) t) .nil }

private def term (t : TTerm) : TLin := { terms := [t] }
private def same (s : Ex) : TLin := term { slot := s }
private def fixed (s width : Ex) : TLin := term { slot := s % width, lane := .fixed (s / width) }
private def gf (c : Nat) : TLin := { const := { c0 := c.toUInt64 } }
private def y : TLin := { const := { c1 := 1 } }

private def plus (a b : TLin) : TLin :=
  { terms := a.terms ++ b.terms, sort := true
    const := { c0 := a.const.c0 ^^^ b.const.c0, c1 := a.const.c1 ^^^ b.const.c1,
               c2 := a.const.c2 ^^^ b.const.c2, c3 := a.const.c3 ^^^ b.const.c3,
               c4 := a.const.c4 ^^^ b.const.c4 } }

private def defineSlot (start count dst : Ex) (a b c : TLin) : TRow :=
  { start, count, a, b, c := plus (same dst) c, dst := some 0 }

private structure Triple where
  x : TLin := {}
  y : TLin := {}
  z : TLin := {}

private def triple (f : Nat → TLin) : Triple := ⟨f 0, f 1, f 2⟩
private def one : Triple := { x := gf 1 }
private def broadcast (base : Nat) : Triple :=
  triple fun j => fixed (.param (.lit (base + j))) 512

private def Triple.add (u v : Triple) : Triple :=
  ⟨plus u.x v.x, plus u.y v.y, plus u.z v.z⟩

private def Triple.list (u : Triple) := [u.x, u.y, u.z]

private structure Columns where
  next : Nat := 13
  rows : Array TRow := #[]

private abbrev Build := StateM Columns

private def reserve (n : Nat) : Build Nat := do
  let s := (← get).next
  modify fun t => { t with next := s + n }
  return s

private def emit (r : TRow) : Build Unit :=
  modify fun t => { t with rows := t.rows.push r }

private def gate (count : Ex) (a b c : TLin) : Build TLin := do
  let s ← reserve 1
  emit (defineSlot 192 count (.lit s) a b c)
  return same (.lit s)

-- Six base-field products in Z³ + Z + 1. Keep the sums linear.
private def mul (a b : Triple) : Build Triple := do
  let x ← gate 64 a.x b.x {}
  let v ← gate 64 a.y b.y {}
  let z ← gate 64 a.z b.z {}
  let xy ← gate 64 (plus a.x a.y) (plus b.x b.y) {}
  let xz ← gate 64 (plus a.x a.z) (plus b.x b.z) {}
  let yz ← gate 64 (plus a.y a.z) (plus b.y b.z) {}
  return ⟨plus (plus x v) (plus z yz), plus (plus x xy) yz, plus (plus x v) xz⟩

-- Fix the exclusive accumulator at one end and constrain all 63 steps.
-- Multiplicative scans have incoming values filled before their products.
private def scan (reverse : Bool) (init : Triple) (factor : Option Triple)
    (add : Triple) : Build (Triple × Triple) := do
  let s ← reserve 3
  let input := triple fun j => same (.lit (s + j))
  let p ← match factor with
    | some f => mul input f
    | none => pure input
  let acc := p.add add
  let step := if reverse then TLane.shift 0 1 else TLane.shift 1 0
  for ((base, value), j) in (init.list.zip acc.list).zipIdx do
    let col := Ex.lit (s + j)
    -- The final additive prefix is assigned directly in ascending lane order.
    let dst : Option Ex := if factor.isNone && !reverse then some 0 else none
    emit { start := if reverse then 255 else 192, count := 1, c := plus (same col) base, dst }
    emit { start := if reverse then 193 else 192, count := 63,
           c := plus (term { slot := col, lane := step }) value, dst }
  return (input, acc)

private def output (lane : Ex) (a : Triple) : Build Unit := do
  let s ← reserve 3
  for (v,j) in a.list.zipIdx do
    emit (defineSlot lane 1 (.lit (s + j)) {} {} v)

private def conjugates (v : TLin) : Build TLin := do
  let s := Ex.lit (← reserve 1)
  emit (defineSlot 192 1 s {} {} v)
  emit (defineSlot 193 63 s {} {} (term { slot := s, frob := 1, lane := .shift 0 1 }))
  return same s

-- Horner from the high bit down, reading words 96, 97, 98 of each lane.
private def sigma (alpha : Triple) : Build Unit := do
  for j in [:3] do
    let coef := term { slot := 12, gf := some (.lit j) }
    let (_, acc) ← scan true {} (some alpha) { x := coef }
    output 192 acc

-- CRT indices a = i mod 64 and d = i mod 3. Only the cubic basis
-- undergoes the period-three permutation after the limbwise squarings.
private def conj (d : Nat) (u : Triple) : Triple :=
  match d with
  | 0 => u
  | 1 => ⟨u.x, u.z, plus u.y u.z⟩
  | _ => ⟨u.x, plus u.y u.z, u.y⟩

private def weight (alpha : Triple) : Build Unit := do
  -- Two exclusive products also work when alpha equals a conjugate of X.
  -- F'(X) = X² + 1 for the GF64 modulus.
  let x ← conjugates (gf 2)
  let inv ← conjugates (gf (GF2_64.inv (GF2_64.ofNat 5)).val)
  let shift := alpha.add { x }
  let (left, _) ← scan false one (some shift) {}
  let (right, _) ← scan true one (some shift) {}
  let p ← mul left right
  let sx ← gate 64 p.x inv {}
  let sy ← gate 64 p.y inv {}
  let sz ← gate 64 p.z inv {}
  let zs ← (List.range 15).mapM fun j => do
    let u := broadcast (13 + 3 * j)
    let a ← conjugates u.x
    let b ← conjugates u.y
    let c ← conjugates u.z
    pure (Triple.mk a b c)
  let mut total : Triple := {}
  for d in [:3] do
    let mut prod := broadcast (4 + 3 * d)
    for (u,j) in zs.zipIdx do
      let r := broadcast (58 + 3 * j)
      prod ← mul prod ((one.add r).add (conj d u))
    total := total.add prod
  let summand ← mul ⟨sx, sy, sz⟩ total
  let (_, sum) ← scan false {} none summand
  output 255 sum

private def port (i : Nat) : TLin :=
  let s := Ex.param (.lit (103 + i))
  term { slot := s % 512, lane := .shift (s / 512) 192 }

-- For coordinate k the low bit is bit k of pos. The remaining bits
-- select the basis of step 8+k of the verifier's 20-dimensional coset.
private def coordinates : Build (Array Nat × Nat) := do
  let tws := twBases 20 16
  let mut cols := #[]
  for k in [:8] do
    let (offset, basis) := tws.getD (8 + k) (GF2_64.ofNat 0, [])
    let mut x := plus (port k) (gf offset.val)
    for (b,j) in basis.zipIdx do
      let t ← gate 45 (port (k + 1 + j)) (gf b.val) {}
      x := plus x t
    cols := cols.push (← get).next
    let _ ← gate 45 {} {} x
  let t ← gate 45 (port 14) y (port 13)
  let expected := (← get).next
  let _ ← gate 45 t y (port 12)
  return (cols, expected)

private def columns : Build (Array Nat × Nat) := do
  let alpha := broadcast 1
  sigma alpha
  weight alpha
  coordinates

-- Pack the exact three message slots used by the scalar sum-check
-- evaluation into a + Y b + Y² c in the receiver's quintic.
private def pack : TItem :=
  let i := Ex.var 0
  let s := Ex.param 1 + 2 * i
  let coeff := fun j : Ex => same (.param (3 + 3 * i + j))
  .region { seg := 0, laneVars := 0, slotVars := 17, tailEnd := some 0,
            rows := .range 129 (items [
              defineSlot 0 1 s (coeff 2) y (coeff 1),
              defineSlot 0 1 (s + 1) (same s) y (coeff 0)]) }

-- Each lane reduces pairs first by coordinate 0, then 1, ..., 6.
-- Coordinate 7 multiplies the high coefficient exactly once.
private def evaluations (cols : Array Nat) (expected : Nat) : TItem := Id.run do
  let start := Ex.param 2
  let col := fun s : Nat => term {
    slot := .lit (s % 128), lane := .stride4 (.lit (192 * 4 + s / 128)) (4 * start) }
  let coeff := fun i : Ex => fixed (.param 1 + 2 * i + 1) 128
  let mut rows : Many TRow := .nil
  for k in [:7] do
    let n := 64 / 2^k
    let dst := Ex.lit (128 - 2 * n) + .var 0
    let input := fun i : Ex => if k == 0 then coeff i else same (.lit (128 - 4 * n) + i)
    let a := input (2 * .var 0 + 1)
    let c := input (2 * .var 0)
    rows := .app rows (.range (.lit n) (.one (defineSlot start 45 dst a (col cols[k]!) c)))
  rows := .app rows (items [
    defineSlot start 45 127 (coeff 128) (col cols[7]!) (same 126),
    { start, count := 45, c := plus (col expected) (same 127) }])
  return .region { seg := 0, laneVars := 10, slotVars := 7,
                   tailStart := start, tailEnd := some (start + 45), rows }

/-- Installed in two phases around the scalar sum-check and final claim. -/
def template : Gen.Tmpl :=
  let ((cols, expected), state) := columns.run {}
  let region := TItem.region {
    seg := 0, laneVars := 8, slotVars := 9, tailStart := 192, tailEnd := some 256
    rows := items state.rows.toList }
  .app (.when (.lt (.param 0) 1) (items [liftLanes 0, liftLanes 1, transpose, region]))
       (.when (.param 0) (items [pack, evaluations cols expected]))

-- Guard the lane layout consumed by the scalar and path pieces.
#guard (columns.run {}).1 == (#[416, 427, 437, 446, 454, 461, 467, 472], 474)
#guard (columns.run {}).2.rows.size == 527

end Dsig.Sheetpan.MachinePcs
