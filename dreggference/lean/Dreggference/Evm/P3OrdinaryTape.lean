-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3S03Program
import Dreggference.Evm.P3NativeOrdinary
import Std.Data.HashMap
import Std.Data.TreeMap

/-!
# The ordinary wiring tapes

`P3NativeOrdinary.progLayout` returns two field elements for the ordinary
gates of a relation: the constant and the matrix reading of the wiring
sumcheck, at the transcript's gate point `u`, table point `v` and side
challenge `gamma`. It reads those values from a tape of XOR and product
instructions that a second contract stores. This file compiles that tape
from a `Shape`, the relation's ordinary gates as sparse lists with the
places of the tape's inputs. `s03` is the S03 instance: the gates at word
49152 and above of `P3S03Graph` (the relocated glue rows, the copies and the
statement gates), `u` of 22 coordinates, `v` of 23 (the share selector
unused). `P3ExitTape` gives the ExitP instance.

The two values are written once, as polynomial expressions (`Form`) over
the inputs and over nine equality tables of input coordinates:

* `constantForm` and `matrixForm` are sums over the relation's own rows.
  `Shape.entries` lists every (side, shift, row, word) a gate side reads and
  `Shape.constEntries` every nonzero literal side constant. A shift's 64 by
  64 bit map is `opMap`, taken from `P3S03Program.opBit`.
* Where a cheaper expression of the same polynomial is known, `checked`
  uses it only after expanding both to the same normal form (`Form.norm`);
  otherwise it keeps the plain sum. `factor`, `rankPairs`, `reduceAxis` and
  `linearForms` propose the cheaper expressions and carry no proof
  obligation. `selector` picks a short expression for a shift whose bit map
  has one of four shapes and the plain sum of products otherwise.

A `Form` has a value in any ring (`Form.eval`) and `Form.run` writes it into
a `Dag` through `xorNode` and `mulNode`, sharing every repeated operation. `compile` builds the tables and
runs the two forms. `schedule` drops unused operations, moves the 64 bit
weights of `u[0:6]` into two runs of registers and regroups the rest into
alternating runs of XORs and products; `simulate` replays the result against
the `Dag` and `program` keeps it only if every register matches.

`tape s03` and `plan s03` are what `P3LocalLink` deploys.
-/
namespace Dreggference.Evm.P3OrdinaryTape
set_option autoImplicit false
open Dsig.Compiler.SlabCircuit Dreggference.Evm.P3S03Graph
open PanZk.Pool.Pool5JoinSplitEvm PanZk.Pool.Pool5JoinSplitEvm.Ports

/-! ## Orderings of sets and keys -/

def cmpPair {α β : Type} (ca : α → α → Ordering) (cb : β → β → Ordering) (p q : α × β) : Ordering :=
  (ca p.1 q.1).then (cb p.2 q.2)

/-- Lexicographic, a proper prefix first. -/
def cmpList {α : Type} (c : α → α → Ordering) : List α → List α → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => (c a b).then (cmpList c as bs)

def cmpNat (a b : Nat) : Ordering := compare a b
def cmpNat2 := cmpPair cmpNat cmpNat
/-- A matrix entry: side, shift tag, shift amount and low index. -/
abbrev Dst := Nat × Nat × Nat × Nat
def cmpDst : Dst → Dst → Ordering := cmpPair cmpNat (cmpPair cmpNat (cmpPair cmpNat cmpNat))

/-- Insert into a sorted list without duplicates. -/
def insertSorted {α : Type} (c : α → α → Ordering) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => match c x y with
    | .lt => x :: y :: ys
    | .eq => y :: ys
    | .gt => y :: insertSorted c x ys

/-- Symmetric difference of two sorted lists. -/
def symmDiff {α : Type} (c : α → α → Ordering) : List α → List α → List α
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => match c x y with
    | .lt => x :: symmDiff c xs (y :: ys)
    | .gt => y :: symmDiff c (x :: xs) ys
    | .eq => symmDiff c xs ys

def sortBy {α : Type} (c : α → α → Ordering) (xs : List α) : List α :=
  xs.mergeSort fun a b => c a b != .gt

/-! ## Polynomial expressions over table entries -/

/-- `atom t i` is entry `i` of table `t`. Table 0 is the inputs. -/
inductive Form where
  | zero
  | one
  | atom (t i : Nat)
  | add (a b : Form)
  | mul (a b : Form)
  deriving Inhabited

namespace Form

def sum (xs : List Form) : Form := xs.foldl add zero
def prod (xs : List Form) : Form := xs.foldl mul one

/-- The value of a form when entry `i` of table `t` is `ρ t i`. -/
def eval {R : Type} [Dsig.Piop.CommRingOps R] (ρ : Nat → Nat → R) : Form → R
  | zero => Dsig.Piop.CommRingOps.zero
  | one => Dsig.Piop.CommRingOps.one
  | atom t i => ρ t i
  | add a b => Dsig.Piop.CommRingOps.add (eval ρ a) (eval ρ b)
  | mul a b => Dsig.Piop.CommRingOps.mul (eval ρ a) (eval ρ b)

/-- A product of atoms, in any order. -/
abbrev Mono := List (Nat × Nat)

def leAtom (a b : Nat × Nat) : Bool := cmpNat2 a b != .gt
def leMono (a b : Mono) : Bool := cmpList cmpNat2 a b != .gt

/-- Drop adjacent equal pairs: their sum is zero in characteristic two. -/
def cancel : List Mono → List Mono
  | a :: b :: rest => if a = b then cancel rest else a :: cancel (b :: rest)
  | xs => xs

def canon (xs : List Mono) : List Mono := cancel (xs.mergeSort leMono)

/-- The monomials of a form in front of `acc`, each factor of a product
reduced first. -/
def expand : Form → List Mono → List Mono
  | zero, acc => acc
  | one, acc => [] :: acc
  | atom t i, acc => [(t, i)] :: acc
  | add a b, acc => expand a (expand b acc)
  | mul a b, acc =>
    let ys := canon (expand b [])
    (canon (expand a [])).foldl
      (fun acc m => ys.foldl (fun acc n => (m ++ n).mergeSort leAtom :: acc) acc) acc

/-- Sorted monomials with sorted atoms, none repeated. Two forms with the
same `norm` have the same value in every commutative ring of characteristic
two. -/
def norm (f : Form) : List Mono := canon (expand f [])

/-- `plan` when it is the same polynomial as `naive`, and `naive` otherwise. -/
def checked (plan naive : Form) : Form := if plan.norm = naive.norm then plan else naive

end Form

/-! ## Sparse GF(2) matrices as sums of outer products -/

/-- Write the edge set as a sum of outer products of a column and a row. Each
step takes the edge `(x, y)` whose row and column have the smallest product
of sizes (ties by `(x, y)`), emits (column `y`, row `x`) and adds that outer
product to the remainder, which clears row `x`. -/
def rankPairs {α β : Type} (ca : α → α → Ordering) (cb : β → β → Ordering)
    (edges : List (α × β)) : List (List α × List β) := Id.run do
  let mut rows : Std.TreeMap α (List β) ca := {}
  let mut cols : Std.TreeMap β (List α) cb := {}
  for (i, j) in edges do
    rows := rows.insert i (insertSorted cb j (rows.getD i []))
    cols := cols.insert j (insertSorted ca i (cols.getD j []))
  let mut out := #[]
  for _ in [0:edges.length + 1] do
    if rows.isEmpty then break
    let mut best : Option (Nat × α × β) := none
    for (x, ys) in rows do
      for y in ys do
        let score := ys.length * (cols.getD y []).length
        let better : Bool := match best with
          | none => true
          | some (s, bx, by_) =>
            (compare score s).then ((ca x bx).then (cb y by_)) == .lt
        if better then best := some (score, x, y)
    let some (_, x, y) := best | break
    let a := rows.getD x []
    let b := cols.getD y []
    out := out.push (b, a)
    for i in b do
      let r := symmDiff cb (rows.getD i []) a
      rows := if r.isEmpty then rows.erase i else rows.insert i r
    for j in a do
      let k := symmDiff ca (cols.getD j []) b
      cols := if k.isEmpty then cols.erase j else cols.insert j k
  return out.toList

/-- For each `x`, factor the pairs (`y`, destination) and key each factor by
the set its `y` values add up to, with `x`. -/
def reduceAxis {X E : Type} (cx : X → X → Ordering) (ce : E → E → Ordering)
    (terms : List ((X × List E) × List Dst)) : List ((List E × X) × List Dst) := Id.run do
  let mut grouped : Std.TreeMap X (List (List E × Dst)) cx := {}
  for ((x, y), active) in terms do
    grouped := grouped.insert x (grouped.getD x [] ++ active.map fun d => (y, d))
  let mut out := #[]
  for (x, edges) in grouped do
    for (ys, active) in rankPairs (cmpList ce) cmpDst edges do
      let mask := ys.foldl (fun m y => symmDiff ce m (sortBy ce y)) []
      out := out.push ((mask, x), active)
  return out.toList

/-- Share the most frequent pair of indices across the sets, the first such
pair on ties, until no pair occurs twice; then add up each set. -/
def linearForms (values : Array Form) (requests : List (List Nat)) : List Form := Id.run do
  let mut forms := (requests.map (sortBy cmpNat)).toArray
  let mut vals := values
  for _ in [0:requests.foldl (fun n f => n + f.length) 0] do
    let mut counts : Std.HashMap (Nat × Nat) (Nat × Nat) := {}
    let mut order := #[]
    for f in forms do
      for (a, rest) in f.zipIdx.map (fun (a, i) => (a, f.drop (i + 1))) do
        for b in rest do
          match counts[(a, b)]? with
          | some (c, i) => counts := counts.insert (a, b) (c + 1, i)
          | none =>
            counts := counts.insert (a, b) (1, order.size)
            order := order.push (a, b)
    let mut best : Option ((Nat × Nat) × Nat) := none
    for p in order do
      let c := (counts.getD p (0, 0)).1
      match best with
      | some (_, m) => if c > m then best := some (p, c)
      | none => best := some (p, c)
    let some ((a, b), c) := best | break
    if c < 2 then break
    let fresh := vals.size
    forms := forms.map fun f =>
      if f.contains a ∧ f.contains b then insertSorted cmpNat fresh ((f.erase a).erase b) else f
    vals := vals.push (.add vals[a]! vals[b]!)
  return forms.toList.map fun f => Form.sum (f.map (vals[·]!))

/-! ## The shape of a relation's ordinary gates -/

/-- What the compiler reads from a relation. Registers below `inputCount`
are the tape's inputs; registers 0 and 1 hold zero and one. `uNodes` and
`vNodes` hold the coordinates of `u` and `v`, the six bit coordinates
first. After its bit coordinates `u` has `rowBits` row coordinates and then
the top coordinates, all one exactly on the ordinary gates; after its bit
coordinates `v` has `wordBits` word coordinates. `entries` lists every
(side, shift, row, word) a gate side reads, rows counted from the first
ordinary gate, `constEntries` every nonzero literal side constant (side,
constant, row), and `fixed` is the rest of the constant reading, below the
top coordinates, as a form over the inputs and tables. -/
structure Shape where
  inputCount : Nat
  uNodes : List Nat
  vNodes : List Nat
  gammaNode : Nat
  rowBits : Nat
  wordBits : Nat
  entries : List (Nat × SlabShiftOp × Nat × Nat)
  constEntries : List (Nat × BitVec 64 × Nat)
  fixed : Form

namespace Shape
variable (S : Shape)

/-- Row coordinates, top coordinates and word coordinates. -/
def rNodes : List Nat := (S.uNodes.drop 6).take S.rowBits
def topNodes : List Nat := S.uNodes.drop (6 + S.rowBits)
def sNodes : List Nat := (S.vNodes.drop 6).take S.wordBits

/-- Table `t + 1` is the equality table of these input coordinates: the bit
weights of `u[0:6]`, the high halves of both bit points, and the row and word
coordinates in five groups (`mono`), with the low seven row coordinates. -/
def tablePoints : List (List Nat) :=
  [S.uNodes.take 6, (S.uNodes.take 6).drop 3, (S.vNodes.take 6).drop 3,
    S.sNodes.take 3 ++ S.rNodes.take 3, (S.sNodes.drop 3).take 2 ++ (S.rNodes.drop 3).take 4,
    S.rNodes.drop 7, (S.sNodes.drop 5).take 5, S.sNodes.drop 10, S.rNodes.take 7]

end Shape

def tU := 1
def tUhi := 2
def tVhi := 3
def tLow := 4
def tMid := 5
def tHiR := 6
def tHiLo := 7
def tHiHi := 8
def tLow7 := 9

/-- Equality weight `i` of a point, coordinate zero the lowest bit. -/
def tab {R : Type} [Dsig.Piop.CommRingOps R] : List R → Nat → R
  | [], _ => Dsig.Piop.CommRingOps.one
  | p :: ps, i => Dsig.Piop.CommRingOps.mul
    (if i % 2 = 1 then p else Dsig.Piop.CommRingOps.add Dsig.Piop.CommRingOps.one p) (tab ps (i / 2))

/-- What entry `i` of table `t` holds when the inputs take the values
`inp`: an input, or an equality weight of the table's point, and zero
outside them. `Form.eval (tableVal inp)` is the value of a form. -/
def tableVal {R : Type} [Dsig.Piop.CommRingOps R] (S : Shape) (inp : Nat → R) (t i : Nat) : R :=
  if t = 0 then (if i < S.inputCount then inp i else Dsig.Piop.CommRingOps.zero)
  else match S.tablePoints[t - 1]? with
    | some pt => if i < 2 ^ pt.length then tab (pt.map inp) i else Dsig.Piop.CommRingOps.zero
    | none => Dsig.Piop.CommRingOps.zero

def inp (n : Nat) : Form := .atom 0 n

section Forms
variable (S : Shape)

def gamma : Form := inp S.gammaNode
def uLo : List Form := (S.uNodes.take 6).map inp
def vLo : List Form := (S.vNodes.take 6).map inp
def rForms : List Form := S.rNodes.map inp

/-! ## Selectors -/

def lit (x : Form) (bit : Bool) : Form := if bit then x else .add .one x

/-- The equality weight of index `i` at a point, as a product of literals. -/
def point (pt : List Form) (i : Nat) : Form :=
  Form.prod (pt.zipIdx.map fun (x, j) => lit x (i.testBit j))

/-- The equality weight of two points. -/
def agree (a b : List Form) : Form :=
  Form.prod ((a.zip b).map fun (x, y) => .add (.add .one x) y)

/-- The sum of the equality weights of the indices below `n`, the highest
coordinate first. -/
def belowRev : List Form → Nat → Form
  | [], n => if n = 0 then .zero else .one
  | x :: xs, n =>
    if n = 0 then .zero
    else if 2 ^ xs.length ≤ n then .add (.add .one x) (.mul x (belowRev xs (n - 2 ^ xs.length)))
    else .mul (.add .one x) (belowRev xs n)

def below (pt : List Form) (n : Nat) : Form := belowRev pt.reverse n

def pairUp : List Form → List (Form × Form)
  | a :: b :: rest => (a, b) :: pairUp rest
  | [a] => [(a, .zero)]
  | [] => []

/-- The multilinear extension of a list of values at a point, by folding
one coordinate at a time, the lowest first. -/
def foldForm : List Form → List Form → Form
  | [], vs => vs.headD .zero
  | t :: ts, vs => foldForm ts ((pairUp vs).map fun (a, b) => .add a (.mul t (.add a b)))

/-- The equality weight of `y = x - 1`. -/
def decrement (x y : List Form) : Form :=
  ((x.zip y).foldl (fun (s : Form × Form) (p : Form × Form) =>
    let both := Form.mul p.1 p.2
    (Form.add (.mul s.1 (.add (.add .one p.1) p.2)) (.mul s.2 (.add p.1 both)),
      Form.mul s.2 (.add p.2 both))) (.zero, .one)).1

/-- The pairs (gate bit, table bit) a shift copies. -/
def opMap (op : SlabShiftOp) : List (Nat × Nat) :=
  (List.range 64).filterMap fun b => (P3S03Program.opBit op b).map fun s => (b, s)

/-- The pairs of a bit map that moves whole bytes. -/
def byteMap (q : List (Nat × Nat)) : List (Nat × Nat) :=
  q.flatMap fun (x, y) => (List.range 8).map fun l => (8 * x + l, 8 * y + l)

/-- `Σ U[b] V[s]` over the pairs `(b, s)` of a shift, where `U` and `V` are
the equality tables of `u[0:6]` and `v[0:6]`. -/
def selector (op : SlabShiftOp) : Form :=
  let p := opMap op
  let q := (p.filter fun (b, s) => b % 8 = 0 ∧ s % 8 = 0).map fun (b, s) => (b / 8, s / 8)
  if p = (List.range 64).map (fun b => (b, b)) then agree (uLo S) (vLo S)
  else if p = (List.range 63).map (fun b => (b + 1, b)) then decrement (uLo S) (vLo S)
  else if p = (List.range 64).map (fun b => (b, (p.headD (0, 0)).2)) then
    point (vLo S) (p.headD (0, 0)).2
  else if p = byteMap q then
    .mul (agree ((uLo S).take 3) ((vLo S).take 3))
      (Form.sum (q.map fun (x, y) => .mul (.atom tUhi x) (.atom tVhi y)))
  else Form.sum (p.map fun (b, s) => .mul (.atom tU b) (point (vLo S) s))

/-! ## The ordinary gates as sparse matrices -/

def sides (r : SlabAndRow) : List SlabLin := [r.a, r.b, r.c]

/-- One entry of the matrix: the equality weights of its row and word, each
split across the tables that hold its bits. -/
def mono (i w : Nat) : Form :=
  .mul (.atom tLow ((i % 8) * 8 + w % 8))
    (.mul (.atom tMid (((i >>> 3) % 16) <<< 2 ||| (w >>> 3) % 4))
      (.mul (.atom tHiR (i >>> 7)) (.mul (.atom tHiHi (w >>> 10)) (.atom tHiLo ((w >>> 5) % 32)))))

def shiftKey (op : SlabShiftOp) : Nat × Nat := (op.toPair.1.toNat, op.toPair.2.toNat)

/-- The high (row, word) pairs and middle indices of each upper factor, and
for each key of the matrix its low and upper outer products. -/
def factor (matrix : List ((Nat × Nat × Nat) × List (Nat × Nat))) :
    List (List (Nat × Nat) × List Nat) × List ((Nat × Nat × Nat) × List Nat × List Nat) :=
  let first := matrix.flatMap fun ((side, tag, n), entries) => entries.map fun (i, w) =>
    ((([(i >>> 7, w >>> 5)], [((i >>> 3) % 16) <<< 2 ||| (w >>> 3) % 4]) : List (Nat × Nat) × List Nat),
      [((side, tag, n, (i % 8) * 8 + w % 8) : Dst)])
  let once := reduceAxis (cmpList cmpNat2) cmpNat first
  let twice := reduceAxis (cmpList cmpNat) cmpNat2 once
  let pairs := sortBy (fun p q => cmpPair (cmpList cmpNat2) (cmpList cmpNat) p.1 q.1) twice
  let f : Std.TreeMap (Nat × Nat × Nat) (Array (Nat × Nat)) (cmpPair cmpNat cmpNat2) := Id.run do
    let mut f := {}
    for ((_, active), j) in pairs.zipIdx do
      for (side, tag, n, l) in active do
        f := f.insert (side, tag, n) ((f.getD (side, tag, n) #[]).push (l, j))
    return f
  (pairs.map (·.1), f.toList.flatMap fun (key, edges) =>
    (rankPairs cmpNat cmpNat edges.toList).map fun (ls, js) => (key, ls, js))

/-- A proposed expression of each key's matrix: sums of products of shared
sums of low entries and of upper factors. -/
def proposal : List ((Nat × Nat × Nat) × Form) :=
  let matrix : Std.TreeMap (Nat × Nat × Nat) (Array (Nat × Nat)) (cmpPair cmpNat cmpNat2) :=
    S.entries.foldl (fun m (side, op, i, w) =>
      let key := (side, shiftKey op)
      m.insert key ((m.getD key #[]).push (i, w))) {}
  let (pairs, rank) := factor (matrix.toList.map fun (k, v) => (k, v.toList))
  let upper := pairs.map fun (hs, ms) =>
    Form.mul
      (Form.sum (hs.map fun (i, j) =>
        .mul (.atom tHiR i) (.mul (.atom tHiHi (j >>> 5)) (.atom tHiLo (j % 32)))))
      (Form.sum (ms.map (.atom tMid ·)))
  let xs := linearForms ((Array.range 64).map (.atom tLow ·)) (rank.map (·.2.1))
  let ys := linearForms upper.toArray (rank.map (·.2.2))
  ((rank.zip xs).zip ys).foldl (fun (groups : List ((Nat × Nat × Nat) × Form)) ((r, l), h) =>
    let p := Form.mul l h
    if groups.any (·.1 == r.1) then
      groups.map fun g => if g.1 == r.1 then (g.1, .add g.2 p) else g
    else groups ++ [(r.1, p)]) []

/-- The distinct (side, shift) pairs of the matrix. -/
def keys : List (Nat × SlabShiftOp) := (S.entries.map fun e => (e.1, e.2.1)).eraseDups

/-- The matrix of one key as the plain sum `Σ R[row] S[word]` over its entries. -/
def keyNaive (key : Nat × SlabShiftOp) : Form :=
  Form.sum ((S.entries.filter fun e => (e.1, e.2.1) = key).map fun e => mono e.2.2.1 e.2.2.2)

/-- The matrix of one key, written as the expression `props` proposes for the
key when `Form.checked` accepts it. The proposals and the plain sum stay
behind their own names so that a proof about the value never has to reduce
`proposal` or `entries`. -/
def keyFormOf (props : List ((Nat × Nat × Nat) × Form)) (key : Nat × SlabShiftOp) : Form :=
  match props.find? (·.1 == (key.1, shiftKey key.2)) with
  | some p => Form.checked p.2 (keyNaive S key)
  | none => keyNaive S key

def keyForm (key : Nat × SlabShiftOp) : Form := keyFormOf S (proposal S) key

def horner (f : Nat → Form) : Form := .add (f 0) (.mul (gamma S) (.add (f 1) (.mul (gamma S) (f 2))))

/-- `f` times every top coordinate. -/
def top (f : Form) : Form := S.topNodes.foldl (fun f n => .mul f (inp n)) f

/-- The matrix reading: the entries of all three sides, weighted by their
shift selectors and powers of `gamma`, at rows whose top bits are set. -/
def matrixForm : Form :=
  let props := proposal S
  top S (horner S fun side =>
    Form.sum (((keys S).filter (·.1 = side)).map fun k => .mul (selector S k.2) (keyFormOf S props k)))

/-- The rows that carry one side constant: `Σ R[row]`. -/
def rowsForm (rows : List Nat) : Form :=
  Form.checked
    (Form.sum ((rankPairs cmpNat cmpNat (rows.map fun i => (i >>> 7, i % 128))).map fun (a, b) =>
      .mul (Form.sum (a.map (.atom tHiR ·))) (Form.sum (b.map (.atom tLow7 ·)))))
    (Form.sum (rows.map fun i => .mul (.atom tHiR (i >>> 7)) (.atom tLow7 (i % 128))))

/-- The weight of a constant word: the bit weights of its set bits. -/
def constSel (c : BitVec 64) : Form :=
  if c = BitVec.allOnes 64 then .one
  else Form.sum (((List.range 64).filter (c.getLsbD ·)).map (.atom tU ·))

def constKeys : List (Nat × BitVec 64) := (S.constEntries.map fun e => (e.1, e.2.1)).eraseDups

/-- The constant reading. -/
def constantForm : Form :=
  top S (.add (horner S fun side =>
    Form.sum (((constKeys S).filter (·.1 = side)).map fun k =>
      .mul (rowsForm ((S.constEntries.filter fun e => (e.1, e.2.1) = k).map (·.2.2))) (constSel k.2)))
    S.fixed)

end Forms

/-- The literals of the row coordinates `rs` from `n` up at row `pos`. -/
def rowSel (rs : List Form) (pos n : Nat) : Form :=
  Form.prod ((rs.zipIdx.drop n).map fun (y, j) => lit y (pos.testBit j))

/-! ## The S03 instance -/

def inputCount := 92

/-- Input nodes: zero, one, `u`, `v`, `gamma` and the 44 statement words
projected onto the bit weights of `u`. -/
def uNodes : List Nat := (List.range 22).map (· + 2)
def vNodes : List Nat := (List.range 23).map (· + 24)
def gammaNode := 47
def pubNodes : List Nat := (List.range 44).map (· + 48)
/-- The 14 row coordinates `u[6:20]` below the two top ones. -/
def rowForms : List Form := ((uNodes.drop 6).take 14).map inp

def copyRow := copyAt - start
def publicRow := publicAt - start

/-- Every (side, shift, row, word) an ordinary gate side reads, rows counted
from `start`: the relocated rows, the two words of each copy and the
statement and zero words. -/
def entries : List (Nat × SlabShiftOp × Nat × Nat) :=
  (words.zipIdx.flatMap fun (row, i) =>
    (sides row).zipIdx.flatMap fun (l, side) => l.terms.map fun (w, op) => (side, op, i, w)) ++
  (copies.zipIdx.flatMap fun ((dst, src), i) =>
    [(1, SlabShiftOp.id, copyRow + i, dst), (2, SlabShiftOp.id, copyRow + i, src)]) ++
  (List.range 45).map fun i =>
    (1, SlabShiftOp.id, publicRow + i, start + if i < 44 then i else zeroWord)

/-- Every nonzero side constant of a relocated row: side, constant and row. -/
def constEntries : List (Nat × BitVec 64 × Nat) :=
  words.zipIdx.flatMap fun (row, i) =>
    (sides row).zipIdx.filterMap fun (l, side) =>
      if l.constWord = 0#64 then none else some (side, l.constWord, i)

/-- The all-ones left sides of the copies and of the 45 statement and zero
gates, and the statement words on their right sides. -/
def fixedForm : Form :=
  .add (.add (.mul (rowSel rowForms copyRow 9) (below (rowForms.take 9) copies.length))
      (.mul (rowSel rowForms publicRow 6) (below (rowForms.take 6) 45)))
    (.mul (.mul (.mul (rowSel rowForms publicRow 6) (inp gammaNode)) (inp gammaNode))
      (foldForm (rowForms.take 6) (pubNodes.map inp)))

/-- The S03 ordinary gates: `u` at inputs 2 to 23 (14 row coordinates, then
the two top ones), `v` at 24 to 46 (16 word coordinates, then the share
selector), `gamma` at 47 and the statement words at 48 to 91. -/
def s03 : Shape where
  inputCount := inputCount
  uNodes := uNodes
  vNodes := vNodes
  gammaNode := gammaNode
  rowBits := 14
  wordBits := 16
  entries := entries
  constEntries := constEntries
  fixed := fixedForm

/-! ## Shared straight-line programs

Nodes below the input count `n0` are the inputs; operation `k` of a `Dag`
is node `n0 + k`. -/

structure Dag where
  ops : Array (Bool × Nat × Nat) := #[]
  memo : Std.HashMap (Bool × Nat × Nat) Nat := {}

abbrev B := StateM Dag

section Build
variable (n0 : Nat)

/-- Operation `k` (product when true) of nodes `a` and `b`, shared. -/
def node (k : Bool) (a b : Nat) : B Nat := do
  let key := if a ≤ b then (k, a, b) else (k, b, a)
  let s ← get
  match s.memo[key]? with
  | some n => pure n
  | none =>
    let n := n0 + s.ops.size
    set ({ ops := s.ops.push key, memo := s.memo.insert key n } : Dag)
    pure n

def xorNode (a b : Nat) : B Nat :=
  if a = 0 then pure b else if b = 0 then pure a else if a = b then pure 0 else node n0 false a b

def mulNode (a b : Nat) : B Nat :=
  if a = 0 ∨ b = 0 then pure 0 else if a = 1 then pure b else if b = 1 then pure a else node n0 true a b

/-- One more coordinate of an equality table: every weight times `1 + x`,
then every weight times `x`. -/
def eqStep (v : List Nat) (x : Nat) : B (List Nat) := do
  let hi ← v.mapM (mulNode n0 · x)
  let lo ← (v.zip hi).mapM fun p => xorNode n0 p.1 p.2
  pure (lo ++ hi)

/-- The equality weights of a point, coordinate zero lowest. -/
def eqT (point : List Nat) : B (Array Nat) := do
  pure (← point.foldlM (eqStep n0) [1]).toArray

/-- Write a form, reading entry `i` of table `t` from node `ρ t i`. -/
def Form.run (ρ : Nat → Nat → Nat) : Form → B Nat
  | .zero => pure 0
  | .one => pure 1
  | .atom t i => pure (ρ t i)
  | .add a b => do xorNode n0 (← a.run ρ) (← b.run ρ)
  | .mul a b => do mulNode n0 (← a.run ρ) (← b.run ρ)

/-- The node of entry `i` of table `t`: an input, or an entry of a built
table, and the zero node outside them. -/
def lookup (tables : List (Array Nat)) (t i : Nat) : Nat :=
  if t = 0 then (if i < n0 then i else 0)
  else ((tables[t - 1]?).bind (·[i]?)).getD 0

end Build

/-- The 64 bit weights of `u[0:6]`, the constant and the matrix. -/
def compile (S : Shape) : B (Array Nat × Nat × Nat) := do
  let tables ← S.tablePoints.mapM (eqT S.inputCount)
  let c ← (constantForm S).run S.inputCount (lookup S.inputCount tables)
  let m ← (matrixForm S).run S.inputCount (lookup S.inputCount tables)
  pure (tables.headD #[], c, m)

/-! ## The instruction streams -/

/-- Operation `k` writes register `n0 + k` for the input count `n0`. The
first `cut` operations are the prefix; registers `bits0 ..< bits0 + 32` and
`bits1 ..< bits1 + 32` hold the bit weights. -/
structure Program where
  ops : Array (Bool × Nat × Nat)
  cut : Nat
  bits0 : Nat
  bits1 : Nat
  constant : Nat
  matrix : Nat

def opVal {R : Type} [Dsig.Piop.CommRingOps R] (k : Bool) (x y : R) : R :=
  if k then Dsig.Piop.CommRingOps.mul x y else Dsig.Piop.CommRingOps.add x y

/-- The value of register `n` of a list of operations when the `n0` inputs
take the values `inp`: input `n` below `n0`, and otherwise operation
`n - n0` applied to the values of its operands. This is the meaning of a
`Dag` and of a `Program`. -/
def den {R : Type} [Dsig.Piop.CommRingOps R] (n0 : Nat) (ops : Array (Bool × Nat × Nat))
    (inp : Nat → R) (n : Nat) : R :=
  if n < n0 then inp n
  else match ops[n - n0]? with
    | some (k, a, b) =>
      if a < n ∧ b < n then opVal k (den n0 ops inp a) (den n0 ops inp b)
      else Dsig.Piop.CommRingOps.zero
    | none => Dsig.Piop.CommRingOps.zero
termination_by n

section Schedule
variable (n0 : Nat)

/-- The registers the results need, as flags over the nodes. -/
def reach (dag : Dag) (roots : Array Nat) : Array Bool := Id.run do
  let mut needed : Array Bool := Array.replicate (n0 + dag.ops.size) false
  for i in roots do needed := needed.set! i true
  for k in (List.range dag.ops.size).reverse do
    if needed[n0 + k]! then
      let (_, a, b) := dag.ops[k]!
      needed := (needed.set! a true).set! b true
  return needed

/-- Keep the operations the bit weights need, in order, then copy the 64
bit weights into fresh registers. Put every other needed operation at the
first level of its kind (XOR even, product odd) at or after both operands,
in program order within a level. -/
def schedule (dag : Dag) (bits : Array Nat) (c m : Nat) : Program := Id.run do
  let early := reach n0 dag bits
  let needed := reach n0 dag (bits ++ #[c, m])
  let mut rename := Array.range (n0 + dag.ops.size)
  let mut ops : Array (Bool × Nat × Nat) := #[]
  for k in [0:dag.ops.size] do
    if early[n0 + k]! then
      let (op, a, b) := dag.ops[k]!
      rename := rename.set! (n0 + k) (n0 + ops.size)
      ops := ops.push (op, rename[a]!, rename[b]!)
  let bits0 := n0 + ops.size
  for b in bits do ops := ops.push (false, rename[b]!, 0)
  let cut := ops.size
  let mut depth : Array Nat := Array.replicate (n0 + dag.ops.size) 0
  let mut levels : Array (Array Nat) := #[]
  for k in [0:dag.ops.size] do
    if needed[n0 + k]! ∧ !early[n0 + k]! then
      let (op, a, b) := dag.ops[k]!
      let mut d := max depth[a]! depth[b]!
      if d % 2 ≠ (if op then 1 else 0) then d := d + 1
      depth := depth.set! (n0 + k) d
      while levels.size ≤ d do levels := levels.push #[]
      levels := levels.modify d (·.push k)
  for level in levels do
    for k in level do
      let (op, a, b) := dag.ops[k]!
      rename := rename.set! (n0 + k) (n0 + ops.size)
      ops := ops.push (op, rename[a]!, rename[b]!)
  return { ops, cut, bits0, bits1 := bits0 + 32, constant := rename[c]!, matrix := rename[m]! }

end Schedule

/-- The key `node` records: its operands in increasing order. -/
def key (k : Bool) (a b : Nat) : Bool × Nat × Nat := if a ≤ b then (k, a, b) else (k, b, a)

/-- The node of `dag` each register of a program holds, found by running the
program: an XOR with register zero copies its operand, and any other
operation is the node `dag` shares for it. -/
def simulate (dag : Dag) : List (Bool × Nat × Nat) → Array Nat → Option (Array Nat)
  | [], σ => some σ
  | (k, a, b) :: rest, σ =>
    match σ[a]?, σ[b]? with
    | some x, some y =>
      if !k ∧ b = 0 then simulate dag rest (σ.push x)
      else match dag.memo[key k x y]? with
        | some n => simulate dag rest (σ.push n)
        | none => none
    | _, _ => none

section Schedule
variable (n0 : Nat)

/-- A program holds the results of `dag` where it says it does. -/
def agrees (dag : Dag) (bits : Array Nat) (c m : Nat) (p : Program) : Bool :=
  match simulate dag p.ops.toList (Array.range n0) with
  | some σ =>
    σ[p.constant]? == some c && σ[p.matrix]? == some m &&
    (List.range 32).all (fun j => σ[p.bits0 + j]? == bits[j]? && σ[p.bits1 + j]? == bits[32 + j]?) &&
    bits.size == 64
  | none => false

/-- Every operation of `dag` in order, then the copies of the bit weights. -/
def plain (dag : Dag) (bits : Array Nat) (c m : Nat) : Program :=
  { ops := dag.ops ++ bits.map fun b => (false, b, 0)
    cut := dag.ops.size + bits.size
    bits0 := n0 + dag.ops.size
    bits1 := n0 + dag.ops.size + 32
    constant := c
    matrix := m }

/-- The scheduled program of compiled results when replaying it reproduces
them, and the unscheduled one otherwise. -/
def programOf : (Array Nat × Nat × Nat) × Dag → Program
  | ((bits, c, m), dag) =>
    let p := schedule n0 dag bits c m
    if agrees n0 dag bits c m p then p else plain n0 dag bits c m

end Schedule

/-- The program of the compiled forms. Written through `programOf` so that a
proof about `program` unfolds it to `programOf _ ((compile S).run {})` and
never reduces the compiler's run. -/
def program (S : Shape) : Program := programOf S.inputCount ((compile S).run {})

def pushU16BE (buf : ByteArray) (v : Nat) : ByteArray :=
  (buf.push (UInt8.ofNat (v / 256 % 256))).push (UInt8.ofNat (v % 256))

/-- The register below which the fallback keeps Solidity's scratch words, the
length word and the basis table. -/
def regBase := 5 + 256

/-- The operations from `k` on as alternating runs of XORs and products,
each behind its length in bytes; `kind` is the run being written and `run`
its operand registers so far. -/
def runs (ops : List (Bool × Nat × Nat)) (kind : Bool) (run tape : ByteArray) : ByteArray :=
  match ops with
  | [] => if run.size = 0 then tape else pushU16BE tape run.size ++ run
  | (k, a, b) :: rest =>
    if k = kind then runs rest kind (pushU16BE (pushU16BE run (regBase + a)) (regBase + b)) tape
    else runs rest k (pushU16BE (pushU16BE ByteArray.empty (regBase + a)) (regBase + b))
      (pushU16BE tape run.size ++ run)

/-- The prefix as 32-bit instructions (the top bit set for a product), then
the runs. -/
def encode (p : Program) : ByteArray :=
  let pre := (p.ops.extract 0 p.cut).foldl (fun buf (op, a, b) =>
    pushU16BE (pushU16BE buf ((if op then 32768 else 0) + a)) b) ByteArray.empty
  runs (p.ops.extract p.cut p.ops.size).toList false ByteArray.empty pre

section Emit

/-- The interpreter's memory and order: the prefix stays below the nibble
tables at register 379, every register below the tape at 5,883, and each run
length in 16 bits; the two blocks of bit weights lie in the prefix, above the
inputs; the constant and matrix registers are registers of the program; and no
prefix operation reads the statement projections, registers `q ..< n0`,
which the interpreter writes only after the prefix. -/
def fitsOf (n0 q : Nat) (p : Program) : Bool :=
  n0 + p.cut ≤ 379 && n0 + p.ops.size ≤ 5883 && p.cut ≤ p.ops.size && p.ops.size ≤ 16383 &&
  n0 ≤ p.bits0 && n0 ≤ p.bits1 && p.bits0 + 32 ≤ n0 + p.cut && p.bits1 + 32 ≤ n0 + p.cut &&
  p.constant < n0 + p.ops.size && p.matrix < n0 + p.ops.size &&
  (List.range p.cut).all fun k => match p.ops[k]? with
    | some (_, a, b) => (decide (a < q) || decide (n0 ≤ a)) && (decide (b < q) || decide (n0 ≤ b))
    | none => true

def planOf (n0 : Nat) (p : Program) : P3NativeOrdinary.Plan :=
  let tape := encode p
  { size := tape.size
    digest := (Dreggference.Evm.keccak256Word tape.data.toList).toNat
    n := n0
    first := 4 * p.cut
    slots := n0 + p.ops.size
    bits0 := p.bits0
    bits1 := p.bits1
    constantAt := p.constant
    matrixAt := p.matrix }

def hex (b : ByteArray) : String :=
  let d := "0123456789abcdef".toList
  String.ofList (b.data.toList.flatMap fun x => [d[x.toNat / 16]!, d[x.toNat % 16]!])

variable (S : Shape)

def tape : ByteArray := encode (program S)
/-- The first statement projection: the inputs after `gamma`. -/
def pubStart : Nat := S.gammaNode + 1

def fits : Bool := fitsOf S.inputCount (pubStart S) (program S)
def plan : P3NativeOrdinary.Plan := planOf S.inputCount (program S)

/-- The `ordinaryTape` and `ordinaryFields` entries a reader needs to run the
tape: input count, prefix bytes, registers, the two bit-weight blocks,
constant and matrix. -/
def entriesJson : String :=
  let prog := program S
  let p := planOf S.inputCount prog
  let fields := [p.n, p.first, p.slots, p.bits0, p.bits1, p.constantAt, p.matrixAt]
  "\"ordinaryTape\":\"" ++ hex (encode prog) ++ "\",\"ordinaryFields\":[" ++
    ",".intercalate (fields.map toString) ++ "]"

/-- The tape as the JSON object `dreggference-p3` reads. -/
def json : String := "{" ++ entriesJson S ++ "}\n"

/-- Every cheaper expression was accepted: each key has a proposal with the
normal form of its plain sum, the scheduled program replays to the compiled
results, and the tape fits the interpreter's memory. -/
def tight : Bool :=
  let r := (compile S).run {}
  let ((bits, c, m), dag) := r
  let props := proposal S
  fitsOf S.inputCount (pubStart S) (programOf S.inputCount r) &&
  agrees S.inputCount dag bits c m (schedule S.inputCount dag bits c m) &&
  (keys S).all fun key => (props.find? (·.1 == (key.1, shiftKey key.2))).any fun p =>
    p.2.norm = (keyNaive S key).norm

end Emit

open Lean Elab Command in
/-- Compare `json` of a shape with the file `dreggference-p3` reads, and
require `tight`. -/
elab "#assert_pinned_tape " shape:ident path:str : command => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let pinned ← IO.FS.readFile (dir / path.getString)
  let s ← liftCoreM <| realizeGlobalConstNoOverload shape
  let (got, ok) ← liftTermElabM <| unsafe do
    let got ← Meta.evalExpr String (mkConst ``String) (mkApp (mkConst ``json) (mkConst s))
    let ok ← Meta.evalExpr Bool (mkConst ``Bool) (mkApp (mkConst ``tight) (mkConst s))
    pure (got, ok)
  unless ok do
    throwError "the ordinary tape fell back to an unoptimized expression or does not fit"
  unless got == pinned do
    throwError "the ordinary tape file differs from the compiled tape"

end Dreggference.Evm.P3OrdinaryTape
