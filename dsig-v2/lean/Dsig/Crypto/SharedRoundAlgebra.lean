/-!
# `Dsig.Crypto.SharedRoundAlgebra` — the conditional rank of `docs/notes/shared-round-algebra.md`

Exact checks over `GF(16) = GF(2)[X]/(X⁴ + X + 1)` with four sumcheck rounds. `rounds f r d`
enumerates the actual Boolean suffix sums of `f`, checks each round against the running claim,
sends every evaluation but the endpoint at one and returns the messages; the final claim must
equal `f r`. `check r d` then evaluates the note's ranks:

* separable masks `zᵢʲ` span `d + 1` message directions;
* the weighted bank of masks `(zᵢᵖ − zᵢ or 1) · Π_{j>i} z_j` has rank `k = 4d` on the messages,
  `k − 1` given the endpoint, and every row's final claim is determined by its free
  coordinates under the fixed insertions;
* three hosts of lengths four, three and two with weights proportional to `1 + z_last` add one
  rank per visible all-ones pad; with all three visible, tying the pads together adds only one
  and revealing the whole bank adds none.

The `#guard`s pin the results at challenges `(2, 3, 4, 5)`, `(1, 1, 1, 1)` and with the first
or last challenge replaced by zero, for degrees 2 and 3.
-/

namespace Dsig.Crypto.SharedRoundAlgebra

/-- `GF(16)`, `X⁴ + X + 1`. -/
def mul (x y : Nat) : Nat := Id.run do
  let mut z := 0
  let mut x := x
  let mut y := y
  for _ in [0:4] do
    if y % 2 = 1 then z := z ^^^ x
    x := if x &&& 8 = 0 then x <<< 1 else (x <<< 1) ^^^ 0x13
    y := y >>> 1
  return z

def prod (xs : List Nat) : Nat := xs.foldl mul 1
def add (xs : List Nat) : Nat := xs.foldl (· ^^^ ·) 0
def inv (x : Nat) : Nat := prod (List.replicate 14 x)

#guard (List.range 15).all fun i => mul (i + 1) (inv (i + 1)) = 1

/-- Rank over `GF(16)` by elimination against normalized pivot rows. -/
def rank (rows : List (List Nat)) : Nat := Id.run do
  let mut pivots : List (Nat × List Nat) := []
  for row0 in rows do
    let mut row := row0
    for _ in [0:row0.length + 1] do
      match row.findIdx? (· ≠ 0) with
      | none => break
      | some j =>
        match pivots.lookup j with
        | none =>
          let c := inv (row.getD j 0)
          pivots := (j, row.map (mul · c)) :: pivots
          break
        | some p =>
          let c := row.getD j 0
          row := List.zipWith (fun x y => x ^^^ mul c y) row p
  return pivots.length

/-- Lagrange interpolation through `0, 1, …` evaluated at `r`. -/
def interpolate (values : List Nat) (r : Nat) : Nat :=
  let nodes := List.range values.length
  add ((values.zipIdx).map fun (v, i) =>
    prod (v :: (nodes.filter (· ≠ i)).map fun j => mul (r ^^^ j) (inv (i ^^^ j))))

def cube : Nat → List (List Nat)
  | 0 => [[]]
  | n + 1 => (cube n).flatMap fun t => [0 :: t, 1 :: t]

/-- Prover messages for `f` at challenges `r`, or `none` if a round or the final claim fails. -/
def rounds (f : List Nat → Nat) (r : List Nat) (d : Nat) : Option (List Nat) := Id.run do
  if add ((cube r.length).map f) ≠ 0 then return none
  let mut messages : List Nat := []
  let mut claim := 0
  for (coin, i) in r.zipIdx do
    let full := (List.range (d + 1)).map fun x =>
      add ((cube (r.length - i - 1)).map fun tail => f (r.take i ++ [x] ++ tail))
    if full.getD 0 0 ^^^ full.getD 1 0 ≠ claim then return none
    messages := messages ++ (full.take 1 ++ full.drop 2)
    claim := interpolate full coin
  if claim ≠ f r then return none
  return some messages

def check (r : List Nat) (d : Nat) : Option (Nat × Nat × Nat × Nat × Nat) := do
  let n := r.length
  let widths := [n, n - 1, n - 2]
  let h := widths.length
  let k := n * d
  let naive ← ((List.range n).flatMap fun i => (List.range (d + 1)).map fun j => (i, j)).mapM
    fun (i, j) => rounds (fun z => prod (List.replicate j (z.getD i 0))) r d
  guard (rank naive = d + 1)
  let mask (i p : Nat) (z : List Nat) : Nat :=
    let x := z.getD i 0
    mul (if p = 0 then 1 else prod (List.replicate p x) ^^^ x) (prod (z.drop (i + 1)))
  let bank ← ((List.range n).flatMap fun i => (0 :: (List.range (d + 1)).drop 2).map fun p =>
      (i, p)).mapM fun (i, p) => do
    let msgs ← rounds (mask i p) r d
    pure (msgs ++ List.replicate h 0 ++ [mask i p r])
  guard (rank (bank.map (·.take k)) = k)
  guard (rank (bank.map (·.drop (k + h))) = 1)
  let last := r.getLast?.getD 0
  let weights := (List.range h).map fun i => mul (i + 2) (1 ^^^ last)
  let pads ← (widths.zipIdx).mapM fun (m, i) => do
    let msgs ← rounds (fun z => prod ([i + 2, 1 ^^^ z.getLast?.getD 0] ++ z)) (r.drop (n - m)) d
    let values := (List.range h).map fun j => if j = i then prod (r.drop (n - m)) else 0
    pure (List.replicate (d * (n - m)) 0 ++ msgs ++ values ++ [0])
  let rows := bank ++ pads
  for row in rows do
    let mut claim := 0
    for (coin, i) in r.zipIdx do
      let sent := (row.drop (d * i)).take d
      claim := interpolate ([sent.getD 0 0, claim ^^^ sent.getD 0 0] ++ sent.drop 1) coin
    guard (claim = row.getLast?.getD 0 ^^^
      add (List.zipWith mul weights ((row.drop k).take h)))
  let visible := (widths.filter fun m => prod (r.drop (n - m)) ≠ 0).length
  let joint := rank rows
  guard (joint = rank (rows.map (·.dropLast)) ∧ joint = k + visible)
  if visible = h then
    let tied := pads.foldl (List.zipWith (· ^^^ ·)) (List.replicate (k + h + 1) 0)
    guard (rank (bank ++ [tied]) = k + 1)
    let identity := (List.range k).map fun i => (List.range k).map fun j => if i = j then 1 else 0
    guard (rank (List.zipWith (· ++ ·) bank identity) = rank identity)
  return (rank naive, k, k - 1, visible, joint)

#guard check [2, 3, 4, 5] 2 = some (3, 8, 7, 3, 11)
#guard check [2, 3, 4, 5] 3 = some (4, 12, 11, 3, 15)
#guard check [1, 1, 1, 1] 2 = some (3, 8, 7, 3, 11)
#guard check [1, 1, 1, 1] 3 = some (4, 12, 11, 3, 15)
#guard check [0, 3, 4, 5] 2 = some (3, 8, 7, 2, 10)
#guard check [0, 3, 4, 5] 3 = some (4, 12, 11, 2, 14)
#guard check [2, 3, 4, 0] 2 = some (3, 8, 7, 0, 8)
#guard check [2, 3, 4, 0] 3 = some (4, 12, 11, 0, 12)

end Dsig.Crypto.SharedRoundAlgebra
