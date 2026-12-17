import Std.Data.HashMap

/-!
# `Dsig.Crypto.SubcubeRank` — the rank law of `docs/notes/subcube-rank.md`

For a degree-5 extension `E` of a prime field `K` with `|K| = p`, `failure p k` is the exact
probability that `k` free address bits leave the span of the folded mask coordinates short of
all of `E` (excluding the selector), and `nine p` the same for the contiguous 8 + 1 mask
layout, as derived in the note.

Over `K = GF(2)`, `E = GF(32) = GF(2)[X]/(X⁵ + X² + 1)`, everything is checked exhaustively by
`#guard`, with subsets of `E` as 32-bit masks:

* each of the 373 nonzero `K`-subspaces `U` (31, 155, 155, 31 and 1 of dimensions 1 to 5)
  has, over the 32 choices of `r`, the dimension distribution of `U + rU` used in the note's
  transition table;
* folding the mask span through three rounds with direct multilinear weights `1 − r` and `r`
  over all `32³` inputs fails with probability exactly `failure 2 3`;
* adding the ninth slot over all `32⁴` inputs fails with probability exactly `nine 2`.
-/

namespace Dsig.Crypto.SubcubeRank

def choose (n k : Nat) : Nat := Id.run do
  let mut c := 1
  for i in [0:k] do
    c := c * (n - i) / (i + 1)
  return c

/-- Failure after `k ≥ 3` free address bits, excluding the selector. -/
def failure (p k : Nat) : Rat :=
  let b : Rat := 1 / (p : Rat) ^ 4
  let a : Rat := 1 / (p : Rat) ^ 2 - b
  let h : Rat := 1 - b
  let growth : List Rat := [1, h, h ^ 2, h * a ^ 2]
  (growth.zipIdx).foldl (fun acc (w, j) => acc + (choose k j : Rat) * b ^ (k - j) * w) 0

/-- Failure of the contiguous 8 + 1 mask layout. -/
def nine (p : Nat) : Rat :=
  let b : Rat := 1 / (p : Rat) ^ 4
  let a : Rat := 1 / (p : Rat) ^ 2 - b
  let h : Rat := 1 - b
  let low := b ^ 3 + 3 * h * b ^ 2 + 3 * h * a * b
  let zeroCornerFour := 3 * h * (h - a) / (p : Rat) ^ 5
  let full := 1 - failure p 3
  let four := failure p 3 - low - zeroCornerFour
  low + zeroCornerFour + four / p + full / (p : Rat) ^ 5

/-- `GF(32) = GF(2)[X] / (X⁵ + X² + 1)`. -/
def mul (x y : Nat) : Nat := Id.run do
  let mut v := 0
  let mut x := x
  let mut y := y
  for _ in [0:5] do
    if y % 2 = 1 then v := v ^^^ x
    x := if x &&& 16 = 0 then x <<< 1 else (x <<< 1) ^^^ 0x25
    y := y >>> 1
  return v

def field : List Nat := List.range 32

/-- Elements of a subset given as a 32-bit mask. -/
def elems (u : Nat) : List Nat := field.filter fun x => u.testBit x

def card (u : Nat) : Nat := (elems u).length

def ofList (xs : List Nat) : Nat := xs.foldl (fun m x => m ||| (1 <<< x)) 0

/-- `{f x y | x ∈ u, y ∈ u}` as a mask. -/
def image2 (u : Nat) (f : Nat → Nat → Nat) : Nat :=
  ofList ((elems u).flatMap fun x => (elems u).map (f x))

def dimOf (u : Nat) : Nat := Nat.log2 (card u)

/-- All `K`-subspaces of each dimension `1 … 5`, built by adjoining one vector at a time. -/
def subspaces : List (List Nat) := Id.run do
  let mut level : List Nat := [1]
  let mut out : List (List Nat) := []
  for _ in [0:5] do
    level := (level.flatMap fun u => (field.filter (!u.testBit ·)).map fun x =>
      u ||| ofList ((elems u).map (· ^^^ x))).eraseDups
    out := out ++ [level]
  return out

/-- Distribution of `dim (U + rU)` over `r`, as `(dimension, count)` sorted by dimension. -/
def spanDims (u : Nat) : List (Nat × Nat) :=
  let ds := field.map fun r => dimOf (image2 u fun x y => x ^^^ mul r y)
  (List.range 6).filterMap fun d =>
    let n := ds.count d
    if n = 0 then none else some (d, n)

def expected : List (List (Nat × Nat)) :=
  [[(1, 2), (2, 30)], [(2, 2), (3, 6), (4, 24)], [(3, 2), (4, 6), (5, 24)], [(4, 2), (5, 30)],
   [(5, 32)]]

#guard field.all fun x => x = 0 || (field.map (mul x)).eraseDups.length = 32
#guard subspaces.map List.length = [31, 155, 155, 31, 1]
#guard (subspaces.zip expected).all fun (us, e) => us.all fun u => spanDims u == e

open Std in
/-- Merged `(span, corner)` states after three folding rounds, with multiplicities. -/
def states : List ((Nat × Nat) × Nat) := Id.run do
  let mut st : HashMap (Nat × Nat) Nat := ({} : HashMap (Nat × Nat) Nat).insert (ofList [0, 1], 1) 1
  for _ in [0:3] do
    let mut next : HashMap (Nat × Nat) Nat := {}
    for ((u, corner), n) in st.toList do
      for r in field do
        let span := image2 u fun x y => mul (1 ^^^ r) x ^^^ mul r y
        let key := (span, mul (1 ^^^ r) corner)
        next := next.insert key (next.getD key 0 + n)
    st := next
  return st.toList

#guard (states.map (·.2)).sum = 32 ^ 3

#guard ((((states.filter fun ((u, _), _) => card u < 32).map (·.2)).sum : Nat) : Rat) / 32 ^ 3
  = failure 2 3

def misses : Nat :=
  (states.flatMap fun ((u, corner), n) => field.filterMap fun r =>
    let base := (elems u).map (mul (1 ^^^ r))
    let extra := mul r corner
    if card (ofList (base ++ base.map (· ^^^ extra))) < 32 then some n else none).sum

#guard (misses : Rat) / 32 ^ 4 = nine 2

end Dsig.Crypto.SubcubeRank
