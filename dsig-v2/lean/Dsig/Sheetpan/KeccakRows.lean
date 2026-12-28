-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dsig.Sheetpan.Chain
import Dsig.Sheetpan.OfList
import Dsig.Piop.KeccakRmfe
import Dsig.Emit.MlDsa.Spec

/-! # The Keccak argument's verifier as rows

A cycle key checks its child's Keccak permutations (twelve rounds, instances packed sixteen at a time, `dsig-keccak-gkr`) in one
segment of 32 lanes of 512 extension slots. This file is the program of those rows. The verifier it lays out is
`Dsig.Piop.KeccakGkrVerify.verifyT`.

One lane of each of two regions does one layer, so a row is written once for the twelve layers:

* `KA`, lanes 0 to 11, has `W = Σ_u K[u] eq(UX, u)`, the weight of layer `l + 1`'s claim at its position point `UX`, where `K` is the
  transpose of theta, rho and pi applied to `eq(X) + β eq(X)∘prev1 + β² eq(X)∘prev2`. Its last row is layer `l + 1`'s final check.
* `KB`, lanes 17 to 28, has the rest of layer `l`: that `s` generates the field, its powers, the packing weights, the product
  polynomial at `s` against the incoming claim, and the next claim with the round constant. Lane 16 holds the top claim, lane 29
  the factor of the input reduction.

A row of a region is `a b = slot i`, `i` its number, until the fixed outputs and checks at the end. `ends` has what is not a layer:
the round constants, and lane 31, which ties the first claim to the random output point and the last to the input claim. `chains`
places the sum-check chains of `Dsig.Sheetpan.Chain` in lanes 12 to 15 and 30, and `links` ties their ends to the layers. The one
parameter of the segment is the number of pack rounds, 9 or 10. -/
namespace Dsig.Sheetpan.KeccakRows

open Gen
open Dsig.Piop.KeccakRmfe (EMBED PROJECT)
set_option autoImplicit false

/-! ## The segment -/

def layers : Nat := 12
def kbLane0 : Nat := 17
def aX := 448
def aUX := aX + 11
def aBeta := aUX + 11
def aEnd := aBeta + 1
def aNz := aEnd + 1
def bS := 432
def bInv64 := bS + 1
def bInv160 := bInv64 + 1
def bU := bInv160 + 1
def bT := bU + 47
def bRc := bT + 3
def bMu := bRc + 7
def bV := bMu + 16
def bF := bV + 1
def bUeval := bF + 1

/-- Bits that a round constant may have. -/
def rcBits : List Nat := [0, 1, 3, 7, 15, 31, 63]
def rho : List Nat := [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]
/-- The lane that pi moves to lane `i`. -/
def piSrc (i : Nat) : Nat := (i % 5 + 3 * (i / 5)) % 5 + 5 * (i % 5)

/-! ## Forms -/

def one : Limbs := { c0 := 1 }
def Limbs.xor (a b : Limbs) : Limbs := ⟨a.c0 ^^^ b.c0, a.c1 ^^^ b.c1, a.c2 ^^^ b.c2, a.c3 ^^^ b.c3, a.c4 ^^^ b.c4⟩

def zero : Lin := {}
def unit : Lin := { const := one }
def slot (s : Nat) : Lin := { terms := [{ slot := s }] }
def slotAt (s : Nat) (d : Int) : Lin := { terms := [{ slot := s, lane := if d = 0 then .same else .shift d }] }
def add (a b : Lin) : Lin := Lin.canon { terms := a.terms ++ b.terms, const := Limbs.xor a.const b.const }
def sum (l : List Lin) : Lin := l.foldl add zero
/-- `k` squarings of a form whose constant is 0 or 1. -/
def frob (k : Nat) (a : Lin) : Lin := Lin.canon { terms := a.terms.map (fun t => { t with frob := t.frob + k }), const := a.const }
/-- A form read `d` lanes away. -/
def shiftLane (d : Int) : LaneRef → LaneRef
  | .same => .shift d
  | .shift e => if e + d = 0 then .same else .shift (e + d)
  | r => r
def shift (d : Int) (a : Lin) : Lin :=
  Lin.canon { terms := a.terms.map (fun t => { t with lane := shiftLane d t.lane }), const := a.const }

instance : Add Lin := ⟨add⟩

/-! ## Rows -/

/-- The rows of one region: the numbered products, then the outputs and checks. -/
structure Rows where
  first : Nat
  prods : Array Row := #[]
  ends : Array Row := #[]

abbrev B := StateM Rows

def mul (x y : Lin) : B Lin := modifyGet fun r =>
  (slot r.prods.size, { r with prods := r.prods.push { start := r.first, count := layers, a := x, b := y, c := slot r.prods.size } })

/-- A form copied into a slot, to keep later forms short. -/
def copy (x : Lin) : B Lin := mul x unit

/-- `x` in the fixed slot `s`. -/
def put (s : Nat) (x : Lin) : B Unit :=
  modify fun r =>
    let q : Row := { start := r.first, count := layers, a := x, b := unit, c := slot s }
    { r with ends := r.ends.push q }

/-- `nz d = 0`, where `nz` is the slot that `ends` makes one. -/
def check (d : Lin) : B Unit :=
  modify fun r =>
    let q : Row := { start := r.first, count := layers, a := { terms := [{ slot := aNz, lane := .fixed 0 }] }, b := d, c := zero }
    { r with ends := r.ends.push q }

def Rows.all (r : Rows) : List Row := (r.prods ++ r.ends).toList

/-- `g 0, …, g (n - 1)`, in order. -/
def tabM (n : Nat) (g : Nat → B Lin) : B (List Lin) := (List.range n).mapM g

def at' (l : List Lin) (i : Nat) : Lin := l.getD i zero

/-! ## The transposed linear layer -/

/-- The equality table of three variables. -/
def eq3 (v : Nat → Lin) : B (List Lin) := do
  let m ← mul (v 0) (v 1)
  let e2 := [unit + v 0 + v 1 + m, v 0 + m, v 1 + m, m]
  let hi ← tabM 4 fun i => mul (at' e2 i) (v 2)
  return (List.range 8).map fun i => if i < 4 then at' e2 i + at' hi i else at' hi (i - 4)

/-- The equality table of five variables at the 25 lanes. -/
def eq25 (v : Nat → Lin) : B (List Lin) := do
  let lo ← eq3 v
  let m ← mul (v 3) (v 4)
  let top := [unit + v 3 + v 4 + m, v 3 + m, v 4 + m, m]
  tabM 25 fun i => mul (at' lo (i % 8)) (at' top (i / 8))

/-- The product of two polynomials of `2 ^ k` coefficients. -/
def karatsuba : Nat → List Lin → List Lin → B (List Lin)
  | 0, a, b => do return [← mul (at' a 0) (at' b 0)]
  | k + 1, a, b => do
    let h := 2 ^ k
    let z0 ← karatsuba k (a.take h) (b.take h)
    let z2 ← karatsuba k (a.drop h) (b.drop h)
    let z1 ← karatsuba k ((List.range h).map fun i => at' a i + at' a (h + i)) ((List.range h).map fun i => at' b i + at' b (h + i))
    return (List.range (4 * h - 1)).map fun i =>
      at' z0 i + (if h ≤ i then at' z1 (i - h) + at' z0 (i - h) + at' z2 (i - h) else zero) +
        (if 2 * h ≤ i then at' z2 (i - 2 * h) else zero)

/-- What the claim rows read of the linear layer: `W`, the two halves of `eq(X)` on the bits of a lane, and `eq(X)` on the lanes with
its two shifts. -/
structure Wiring where
  w : Lin
  lo : List Lin
  hi : List Lin
  lanes : List Lin

def usedRotations : List Nat := (List.range 64).filter fun r => rho.any fun q => q = r || (q + 1) % 64 = r

def wiring (x u : Nat → Lin) (β : Lin) : B Wiring := do
  let xLo ← eq3 x
  let xHi ← eq3 fun i => x (3 + i)
  let uLo ← eq3 u
  let uHi ← eq3 fun i => u (3 + i)
  let cLo ← karatsuba 3 xLo uLo.reverse
  let cHi ← karatsuba 3 xHi uHi.reverse
  let cLo ← tabM 15 fun i => copy (at' cLo i)
  let cHi ← tabM 15 fun i => copy (at' cHi i)
  let hiRot := (List.range 8).map fun r => if r = 0 then at' cHi 7 else at' cHi (7 + r) + at' cHi (r - 1)
  let ex ← eq25 fun i => x (6 + i)
  let eu ← eq25 fun i => u (6 + i)
  let cu ← tabM 5 fun c => copy (sum ((List.range 5).map fun y => at' eu (c + 5 * y)))
  let z ← usedRotations.mapM fun r => do
    let p0 ← mul (at' cLo (7 + r % 8)) (at' hiRot (r / 8))
    if r % 8 = 0 then return (r, p0)
    let p1 ← mul (at' cLo (r % 8 - 1)) (at' hiRot ((r / 8 + 1) % 8))
    return (r, p0 + p1)
  let zs := fun r => (z.lookup r).getD zero
  let t ← tabM 25 fun s => do
    let p0 ← mul (at' eu s + at' cu ((s + 4) % 5)) (zs (rho.getD s 0))
    let p1 ← mul (at' cu ((s + 1) % 5)) (zs ((rho.getD s 0 + 1) % 64))
    return p0 + p1
  let e1 ← tabM 25 fun i => mul β (at' ex i)
  let e2 ← tabM 25 fun i => mul (frob 1 β) (at' ex i)
  let lanes := (List.range 25).map fun b => at' ex b + at' e1 ((b % 5 + 4) % 5 + 5 * (b / 5)) + at' e2 ((b % 5 + 3) % 5 + 5 * (b / 5))
  let ps ← tabM 25 fun b => mul (at' lanes b) (at' t (piSrc b))
  return { w := sum ps, lo := xLo, hi := xHi, lanes }

def layerA : B Wiring := do
  let w ← wiring (fun i => slot (aX + i)) (fun i => slot (aUX + i)) (slot aBeta)
  let f ← mul w.w (slotAt bF (kbLane0 + 1))
  check (slot aEnd + f)
  return w

/-! ## The claims -/

/-- `s ^ b` for `b < 24`: an odd power is a product, an even one the square of its half. -/
def powers (s : Lin) : B (List Lin) :=
  (List.range 22).foldlM (init := [unit, s]) fun pw i => do
    let b := i + 2
    if b % 2 = 1 then return pw ++ [← mul s (at' pw (b - 1))]
    let half := at' pw (b / 2)
    let base ← if half.terms.any fun t => t.frob ≠ 0 then copy half else pure half
    return pw ++ [frob 1 base]

def embedAt (pw : List Lin) (mask : Nat) : Lin := sum (((List.range 24).filter fun b => mask.testBit b).map (at' pw))

/-- The bits of the state before the linear layer that column parity and rotation bring to bit `z` of lane 0. -/
def reads (z : Nat) : List (Nat × Nat) :=
  (0, z) :: (List.range 5).flatMap fun y => [(1 + 5 * y, z), (4 + 5 * y, (z + 1) % 64)]
/-- Where rho and pi put bit `z` of lane `s`. -/
def moved (q : Nat × Nat) : Nat × Nat :=
  (((List.range 25).find? fun i => piSrc i = q.1).getD 0, (q.2 + rho.getD q.1 0) % 64)

/-- The rows' stores of shared products: `eq(X)` on bit `z`, and lane times bit. -/
structure Seen where
  bits : List (Nat × Lin) := []
  prods : List ((Nat × Nat) × Lin) := []

def readBit (w : Wiring) (c : Seen) (q : Nat × Nat) : B (Lin × Seen) := do
  let back := shift (-(kbLane0 : Int))
  match c.prods.lookup q with
  | some v => return (v, c)
  | none =>
    let (e, c) ← match c.bits.lookup q.2 with
      | some e => pure (e, c)
      | none =>
        let e ← mul (back (at' w.lo (q.2 % 8))) (back (at' w.hi (q.2 / 8)))
        pure (e, { c with bits := (q.2, e) :: c.bits })
    let v ← mul (back (at' w.lanes q.1)) e
    return (v, { c with prods := (q, v) :: c.prods })

/-- `K[z]` at the bits a round constant may have. -/
def constantWeights (w : Wiring) : B (List Lin) := do
  let (out, _) ← rcBits.foldlM (init := (([] : List Lin), ({} : Seen))) fun (out, c) z => do
    let (ts, c) ← ((reads z).map moved).foldlM (init := (([] : List Lin), c)) fun (ts, c) q => do
      let (v, c) ← readBit w c q
      return (ts ++ [v], c)
    return (out ++ [sum ts], c)
  return out

def layerB (w : Wiring) : B Unit := do
  let s := slot bS
  let u := fun c => slot (bU + c)
  let t := fun i => slot (bT + i)
  let g64 ← mul (s + frob 64 s) (slot bInv64)
  let g160 ← mul (s + frob 160 s) (slot bInv160)
  let pw ← powers s
  let κ := embedAt pw (EMBED.foldl (· ^^^ ·) 0)
  let h ← (List.range 46).foldlM (init := u 46) fun h i => do return (← mul h s) + u (45 - i)
  let fa ← mul κ (t 0)
  let fb ← mul (κ + t 1) (t 2)
  let k ← constantWeights w
  let rs ← tabM 7 fun i => mul (slot (bRc + i)) (at' k i)
  let β := shift (-(kbLane0 : Int)) (slot aBeta)
  let v1 ← mul β (t 1)
  let v2 ← mul (frob 1 β) (t 2)
  let v3 ← mul κ (sum rs)
  let q ← tabM 16 fun i =>
    mul (slotAt (bMu + i) (-1)) (sum (((List.range 47).filter fun c => (PROJECT.getD i 0).testBit c).map u))
  for i in List.range 16 do put (bMu + i) (embedAt pw (EMBED.getD i 0))
  put bV (sum [t 0, v1, v2, v3])
  put bF (fa + fb)
  put bUeval h
  check (g64 + unit)
  check (g160 + unit)
  check (sum q + slotAt bV (-1))

/-- The rows of `KA` and of `KB`, twelve lanes each. -/
def runA : Wiring × Rows := layerA.run { first := 0 }
def rowsA : List Row := runA.2.all
def rowsB : List Row := ((layerB runA.1).run { first := kbLane0 }).2.all

/-! ## The ends -/

def boundary : Nat := 31
/-- The random output point: 26 slots at the end of lane 31, the claimed values below it. -/
def r0 : Nat := 32 * 512 - 26
def topValue : Nat := r0 - 1
def inputValue : Nat := r0 - 2
def packBase : Nat := 12 * 64
/-- The lane of eight slots where the position chain of layer `l` starts, and that of the input reduction. -/
def pos (l : Nat) : Nat := if l < 9 then 912 + 12 * l else 1920 + 12 * (l - 9)
def input : Nat := 1956

def ka (l s : Nat) : Nat := l * 512 + s
def kb (l s : Nat) : Nat := ka (kbLane0 + l) s
/-- Slot `id` of the segment, from any lane. -/
def read (id : Nat) : Lin := { terms := [{ slot := id % 512, lane := .fixed (id / 512) }] }

/-- Rows of lane 31, in the order written. -/
abbrev E := StateM (Array Row)

def emul (x y : Lin) : E Lin := modifyGet fun r =>
  let s := (r.filter fun q => q.a ≠ zero).size
  (slot s, r.push { start := boundary, count := 1, a := x, b := y, c := slot s })
def echeck (id : Nat) (v : Lin) : E Unit := modify fun r => r.push { start := boundary, count := 1, c := read id + v }
def eprod : List Lin → E Lin
  | [] => pure unit
  | x :: xs => xs.foldlM emul x
/-- The factor of `eq` that bit `i` of `z` chooses. -/
def place (v : Lin) (i z : Nat) : Lin := if z.testBit i then v else v + unit

def rc (r : Nat) : UInt64 := Dsig.Emit.MlDsa.keccakRC.getD r 0

def ends31 : E Unit := do
  let r := fun i => read (r0 + i)
  let x := fun i => read (ka 0 (aX + i))
  let mu ← (List.range 4).foldlM (init := [unit]) fun mu b => do
    let hi ← mu.mapM fun m => emul m (r (11 + b))
    return (mu.zip hi).map (fun (m, h) => m + h) ++ hi
  for i in List.range 16 do echeck (ka 16 (bMu + i)) (at' mu i)
  let top ← (rcBits.filter fun z => (rc 23).toNat.testBit z).foldlM (init := read topValue) fun top z => do
    return top + (← eprod ((List.range 11).map fun i => place (r i) i z))
  echeck (ka 16 bV) top
  -- The 1,600 places are three dyadic intervals.
  let w ← [(0, 10), (1024, 9), (1536, 6)].foldlM (init := zero) fun w (base, free) => do
    let part ← eprod ((List.range free).map fun i => unit + r i + x i)
    let part ← ((List.range 11).drop free).foldlM (init := part) fun part i => do
      emul (← emul part (place (r i) i base)) (place (x i) i base)
    return w + part
  let topEnd ← emul w (read (kb 0 bF))
  echeck ((pos 0 + 11) * 8) topEnd
  let folded ← (List.range 4).foldlM (init := (List.range 16).map fun i => read (kb 11 (bMu + i))) fun f b =>
    (List.range (f.length / 2)).mapM fun i => do
      return at' f (2 * i) + (← emul (at' f (2 * i) + at' f (2 * i + 1)) (read ((input + 11 + b) * 8 + 3)))
  let factor ← emul (at' folded 0) (read inputValue)
  echeck (kb 12 bF) factor

/-- The slot that multiplies every check is one, and the round constants of the layers are the permutation's. -/
def constants : List Row :=
  { start := 0, count := 1, c := slot aNz + unit } ::
  (List.range layers).flatMap fun l => (List.range 7).map fun i =>
    { start := kbLane0 + l, count := 1,
      c := slot (bRc + i) + (if l < 11 ∧ (rc (22 - l)).toNat.testBit (rcBits.getD i 0) then unit else zero) }

def rowsEnds : List Row := constants ++ (ends31.run #[]).2.toList

/-! ## Templates -/

def lanE : LaneRef → TLane
  | .same => .same
  | .shift d => .shift (.lit d.toNat) (.lit (-d).toNat)
  | .child d => .child (.lit d.toNat) (.lit (-d).toNat)
  | .stride4 d => .stride4 (.lit d.toNat) (.lit (-d).toNat)
  | .fixed l => .fixed (.lit l)
def linE (l : Lin) : TLin :=
  { const := l.const, terms := l.terms.map fun t => { slot := .lit t.slot, frob := .lit t.frob, lane := lanE t.lane, gf := t.gf.map .lit } }
def rowE (r : Row) : TRow := { start := .lit r.start, count := .lit r.count, a := linE r.a, b := linE r.b, c := linE r.c }
def regionE (rows : List Row) : TRegion := { seg := 0, laneVars := 5, slotVars := 9, rows := ofList (rows.map rowE) }

/-- The layers' rows alone, for a segment that another circuit surrounds. -/
def layerRowsA : Tmpl := .one (.region (regionE rowsA))
def layerRowsB : Tmpl := .one (.region (regionE rowsB))

def rounds : Ex := .param 0
def packs (l : Nat) : Ex := .lit packBase + .lit l * (rounds + 1)

def placed (start count : Ex) (rows : List TRow) : Many TRow := ofList (rows.map fun r => { r with start, count })

def chains : TRegion :=
  { seg := 0, laneVars := 11, slotVars := 3, tailEnd := some 0,
    rows := .app (placed (.lit packBase) (12 * (rounds + 1) - 1) Chain.gruenRows)
      (.app (placed (.lit (pos 0)) (.lit 107) Chain.deg3mRows)
        (.app (placed (.lit (pos 9)) (.lit 35) Chain.deg3mRows) (placed (.lit input) 15 Chain.deg2Rows))) }

def link (src : Ex) (srcStride : Nat) (dst : Ex) (dstStride : Nat) (count : Ex) : TItem :=
  .link { srcSeg := 0, srcBase := src * 8, srcStride := .lit srcStride, dstSeg := 0, dstBase := dst * 8, dstStride := .lit dstStride,
          count, pairs := .range 5 (.one (.var 0, .var 0)), copy := false }

def layerLinks (l : Nat) : List TItem :=
  let p := packs l
  let x : Nat := pos l
  let ux := if l = 11 then input * 8 + 3 else pos (l + 1) * 8 + 4
  let fin := if l = 11 then input + 15 else pos (l + 1) + 11
  [if l = 0 then link (.lit (r0 + 15)) 3 (p * 8 + 3) 6 rounds else link (packs (l - 1) * 8 + 4) 6 (p * 8 + 3) 6 rounds,
   link (.lit (kb l bUeval)) 3 (p * 8) 3 1,
   link ((p + rounds) * 8) 3 (.lit (x * 8)) 3 1,
   link (.lit (x * 8 + 4)) 6 (.lit (ka l aX)) 3 11,
   link (.lit ux) 6 (.lit (ka l aUX)) 3 11,
   link (.lit (fin * 8)) 3 (.lit (ka l aEnd)) 3 1]

def links : List TItem := (List.range layers).flatMap layerLinks ++ [link (.lit (kb 11 bV)) 3 (.lit (input * 8)) 3 1]

/-- The whole segment. -/
def template : Tmpl :=
  ofList ([.region { regionE rowsA with minRowVars := 9, tailEnd := some 16 },
    .region { regionE (rowsB ++ rowsEnds) with minRowVars := 9, tailStart := 16, tailEnd := some 32 },
    .region chains] ++ links)

end Dsig.Sheetpan.KeccakRows
