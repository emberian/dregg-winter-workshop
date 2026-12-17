-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.P3S03Graph
import Dreggference.Evm.P3NativeOrdinary
import Std.Data.HashMap
import Std.Data.TreeMap

/-!
# The S03 ordinary wiring tape

`P3NativeOrdinary.progLayout` returns two field elements for the S03 gates at
word 49152 and above (the relocated glue rows, the copies and the statement
gates of `P3S03Graph`): the constant and the matrix reading of the wiring
sumcheck, at the transcript's gate point `u` (22 coordinates), table point
`v` (23 coordinates, the share selector unused) and side challenge `gamma`.
It reads those values from a tape of XOR and product instructions that a
second contract stores. This file compiles that tape from `P3S03Graph`.

* `Dag` is a straight-line program over 92 inputs: zero, one, `u`, `v`,
  `gamma` and the 44 statement words already projected onto the bit weights
  of `u`. `node` shares every repeated operation and `xor` and `mul` fold the
  identities `0 + x`, `x + x`, `0 x` and `1 x`.
* `descriptor` lists, for each side and shift of the ordinary gates, the
  pairs (gate row, table word) it reads, and the rows of each nonzero side
  constant. `factor` splits each pair into a low (3 + 3 bit), middle (4 + 2
  bit) and high (7 + 11 bit) part, groups the high and middle parts in two
  passes of `reduceAxis`, and writes each remaining sparse matrix over GF(2)
  as a sum of outer products with `rankPairs`. `linearForms` shares repeated
  XOR pairs between those outer products.
* `compile` builds the bit weights of `u[0:6]`, the constant and the matrix.
  `program` keeps the operations they need, in order, as 32-bit instructions.
  `schedule` keeps the bit-weight prefix and regroups the rest into
  alternating runs of XORs and products, each behind a two-byte length.

`tape` and `plan` are what `P3LocalLink` deploys. `P3LocalLink.tape` beside
this file holds the bytes of the published Sepolia book, and
`#assert_pinned_tape` compares `tape` with it on every build.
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

/-! ## Shared straight-line programs -/

def inputCount := 92

structure Dag where
  ops : Array (Bool × Nat × Nat) := #[]
  memo : Std.HashMap (Bool × Nat × Nat) Nat := {}

abbrev B := StateM Dag

/-- Operation `k` (product when true) of nodes `a` and `b`, shared. -/
def node (k : Bool) (a b : Nat) : B Nat := do
  let key := if a ≤ b then (k, a, b) else (k, b, a)
  let s ← get
  match s.memo[key]? with
  | some n => pure n
  | none =>
    let n := inputCount + s.ops.size
    set ({ ops := s.ops.push key, memo := s.memo.insert key n } : Dag)
    pure n

def xor (a b : Nat) : B Nat :=
  if a = 0 then pure b else if b = 0 then pure a else if a = b then pure 0 else node false a b

def mul (a b : Nat) : B Nat :=
  if a = 0 ∨ b = 0 then pure 0 else if a = 1 then pure b else if b = 1 then pure a else node true a b

/-- XOR of `f x` over `xs`, each term built just before it is added. -/
def totalM {α : Type} (xs : List α) (f : α → B Nat) : B Nat :=
  xs.foldlM (fun acc x => do xor acc (← f x)) 0

def total (xs : List Nat) : B Nat := totalM xs pure

def prodM {α : Type} (xs : List α) (f : α → B Nat) : B Nat :=
  xs.foldlM (fun acc x => do mul acc (← f x)) 1

/-- One more coordinate of an equality table: every weight times `1 + x`,
then every weight times `x`. -/
def eqStep (v : List Nat) (x : Nat) : B (List Nat) := do
  let hi ← v.mapM (mul · x)
  let lo ← (v.zip hi).mapM fun p => xor p.1 p.2
  pure (lo ++ hi)

/-- The equality weights of a point, coordinate zero lowest. -/
def eqT (point : List Nat) : B (Array Nat) := do
  pure (← point.foldlM eqStep [1]).toArray

def matchT (a b : List Nat) : B Nat := prodM (a.zip b) fun p => do xor (← xor 1 p.1) p.2

/-- The equality weight of `y = x - 1`. -/
def decrement (x y : List Nat) : B Nat := do
  let mut clear := 0
  let mut borrow := 1
  for (a, b) in x.zip y do
    let both ← mul a b
    let l ← mul clear (← xor (← xor 1 a) b)
    clear ← xor l (← mul borrow (← xor a both))
    borrow ← mul borrow (← xor b both)
  return clear

/-- The shift selectors over the bit coordinates `r` (gate) and `s` (word). -/
def shifts (keys : List (Nat × Nat)) (r s : List Nat) : B (Std.TreeMap (Nat × Nat) Nat cmpNat2) := do
  let lo ← matchT (r.take 3) (s.take 3)
  let a ← eqT (r.drop 3)
  let b ← eqT (s.drop 3)
  let last ← prodM s pure
  let v00 ← matchT r s
  let v11 ← decrement r s
  let v263 ← mul (← prodM r fun x => xor 1 x) last
  let mut values : Std.TreeMap (Nat × Nat) Nat cmpNat2 :=
    ((({} : Std.TreeMap (Nat × Nat) Nat cmpNat2).insert (0, 0) v00).insert (1, 1) v11 |>.insert
      (3, 63) last).insert (2, 63) v263
  let todo := (sortBy cmpNat2 (keys.filter fun k => !values.contains k)).eraseDups
  for (tag, n) in todo do
    if tag = 5 ∧ values.contains (2, n) ∧ values.contains (1, 64 - n) then
      values := values.insert (5, n) (← xor (values.getD (2, n) 0) (values.getD (1, 64 - n) 0))
    else
      let pairs := (List.range 8).filterMap fun (x : Nat) =>
        let y : Int := (x : Int) + (if tag = 1 then -((n / 8 : Nat) : Int) else ((n / 8 : Nat) : Int))
        if tag = 5 then some (x, (y % 8).toNat)
        else if 0 ≤ y ∧ y < 8 then some (x, y.toNat) else none
      let t ← totalM pairs fun p => mul a[p.1]! b[p.2]!
      values := values.insert (tag, n) (← mul lo t)
  return values

/-- Share the most frequent pair of indices across the sets, the first such
pair on ties, until no pair occurs twice; then add up each set. -/
def linearForms (values : Array Nat) (requests : List (List Nat)) : B (List Nat) := do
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
    vals := vals.push (← xor vals[a]! vals[b]!)
  forms.toList.mapM fun f => total (f.map (vals[·]!))

/-! ## The ordinary gates as sparse matrices -/

def copyRow := copyAt - start
def publicRow := publicAt - start

def sides (r : SlabAndRow) : List SlabLin := [r.a, r.b, r.c]

/-- The rows of each nonzero side constant and the (row, word) pairs of each
side and shift, rows counted from `start`. -/
def descriptor : List ((Nat × Nat) × List Nat) × List ((Nat × Nat × Nat) × List (Nat × Nat)) :=
  Id.run do
    let mut constants : Std.TreeMap (Nat × Nat) (Array Nat) cmpNat2 := {}
    let mut matrix : Std.TreeMap (Nat × Nat × Nat) (Array (Nat × Nat))
      (cmpPair cmpNat cmpNat2) := {}
    for (row, i) in words.zipIdx do
      for (l, side) in (sides row).zipIdx do
        let k := l.constWord.toNat
        if k ≠ 0 then constants := constants.insert (side, k) ((constants.getD (side, k) #[]).push i)
        for (w, op) in l.terms do
          let key := (side, op.toPair.1.toNat, op.toPair.2.toNat)
          matrix := matrix.insert key ((matrix.getD key #[]).push (i, w))
    let mut extra := #[]
    for ((dst, src), i) in copies.zipIdx do
      extra := extra.push ((1, 0, 0), (copyRow + i, dst)) |>.push ((2, 0, 0), (copyRow + i, src))
    for i in [0:45] do
      extra := extra.push ((1, 0, 0), (publicRow + i, start + if i < 44 then i else zeroWord))
    for (key, e) in extra do
      matrix := matrix.insert key ((matrix.getD key #[]).push e)
    return (constants.toList.map fun (k, v) => (k, v.toList),
      matrix.toList.map fun (k, v) => (k, v.toList))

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

/-! ## The compiled maps -/

/-- The 64 bit weights of `u[0:6]`, the constant and the matrix. -/
def compile : B (Array Nat × Nat × Nat) := do
  let x := List.range inputCount
  let u := (x.drop 2).take 22
  let v := (x.drop 24).take 23
  let gamma := 47
  let pub := x.drop 48
  let r := (u.drop 6).take 14
  let s := (v.drop 6).take 16
  let (constants, matrix) := descriptor
  let (pairs, rank) := factor matrix
  let bits ← eqT (u.take 6)
  -- The statement words folded over the low six row coordinates.
  let mut folded := pub.toArray
  for t in r.take 6 do
    if folded.size % 2 = 1 then folded := folded.push 0
    let mut next := #[]
    for i in [0:folded.size / 2] do
      let a := folded[2 * i]!
      next := next.push (← xor a (← mul t (← xor a folded[2 * i + 1]!)))
    folded := next
  let select (pos n : Nat) : B Nat :=
    prodM ((r.zipIdx.drop n)) fun (y, j) =>
      if ((pos - start) >>> j) % 2 = 1 then pure y else xor 1 y
  let r7 := r[7]!
  let r8 := r[8]!
  let mut fixed ← mul (← select copyAt 9) (← xor 1 (← mul r7 r8))
  let pubSel ← select publicAt 6
  let lowRows ← eqT (r.take 6)
  fixed ← xor fixed (← mul pubSel (← total (lowRows.toList.take 45)))
  let pubSel ← select publicAt 6
  fixed ← xor fixed (← mul (← mul (← mul pubSel gamma) gamma) folded[0]!)
  let hiR ← eqT (r.drop 7)
  -- The side constants of the relocated rows.
  let low7 ← eqT (r.take 7)
  let bitW ← eqT (u.take 6)
  let mut out := #[0, 0, 0]
  for ((side, c), active) in constants do
    let edges := active.map fun i => (i >>> 7, i % 128)
    let z ← totalM (rankPairs cmpNat cmpNat edges) fun (A, B) => do
      mul (← total (A.map (hiR[·]!))) (← total (B.map (low7[·]!)))
    let sel ← if c = 2 ^ 64 - 1 then pure 1
      else total (((List.range 64).filter fun j => c.testBit j).map (bitW[·]!))
    out := out.set! side (← xor out[side]! (← mul z sel))
  let cm ← xor out[0]! (← mul gamma (← xor out[1]! (← mul gamma out[2]!)))
  let const ← mul (← mul (← xor cm fixed) u[20]!) u[21]!
  -- The matrix.
  let hiLo ← eqT ((s.drop 5).take 5)
  let hiHi ← eqT (s.drop 10)
  let low ← eqT (s.take 3 ++ r.take 3)
  let mid ← eqT ((s.drop 3).take 2 ++ (r.drop 3).take 4)
  let upper ← pairs.mapM fun (hs, ms) => do
    let h ← totalM hs fun (i, j) => do mul hiR[i]! (← mul hiHi[j >>> 5]! hiLo[j % 32]!)
    mul h (← total (ms.map (mid[·]!)))
  let xs ← linearForms low (rank.map (·.2.1))
  let ys ← linearForms upper.toArray (rank.map (·.2.2))
  let mut groups : Array ((Nat × Nat × Nat) × Nat) := #[]
  for (((key, _, _), l), h) in (rank.zip xs).zip ys do
    let p ← mul l h
    match groups.findIdx? (·.1 == key) with
    | some k => groups := groups.set! k (key, ← xor groups[k]!.2 p)
    | none => groups := groups.push (key, p)
  let shift ← shifts (matrix.map fun (k, _) => (k.2.1, k.2.2)) (u.take 6) (v.take 6)
  let mut vars := #[0, 0, 0]
  for ((side, tag, n), w) in groups do
    vars := vars.set! side (← xor vars[side]! (← mul (shift.getD (tag, n) 0) w))
  let lm ← xor vars[0]! (← mul gamma (← xor vars[1]! (← mul gamma vars[2]!)))
  let lin ← mul (← mul lm u[20]!) u[21]!
  return (bits, const, lin)

/-! ## The instruction streams -/

def pushU16BE (buf : ByteArray) (v : Nat) : ByteArray :=
  (buf.push (UInt8.ofNat (v / 256 % 256))).push (UInt8.ofNat (v % 256))

/-- The register below which the fallback keeps Solidity's scratch words, the
length word and the basis table. -/
def regBase := 5 + 256

structure Program where
  /-- Kept operations in order, operands renamed. -/
  ops : Array (Bool × Nat × Nat)
  bits : Array Nat
  constant : Nat
  matrix : Nat

/-- Keep the operations the three results need, renumbered in order. -/
def program : Program :=
  let ((bits, c, m), dag) := compile.run {}
  let size := inputCount + dag.ops.size
  let needed := Id.run do
    let mut needed : Array Bool := Array.replicate size false
    for i in bits ++ #[c, m] do needed := needed.set! i true
    for k in (List.range dag.ops.size).reverse do
      if needed[inputCount + k]! then
        let (_, a, b) := dag.ops[k]!
        needed := (needed.set! a true).set! b true
    return needed
  let (rename, ops) := Id.run do
    let mut rename := (Array.range size)
    let mut ops := #[]
    for k in [0:dag.ops.size] do
      if needed[inputCount + k]! then
        let (op, a, b) := dag.ops[k]!
        rename := rename.set! (inputCount + k) (inputCount + ops.size)
        ops := ops.push (op, rename[a]!, rename[b]!)
    return (rename, ops)
  { ops, bits := bits.map (rename[·]!), constant := rename[c]!, matrix := rename[m]! }

def encode (ops : Array (Bool × Nat × Nat)) : ByteArray :=
  ops.foldl (fun buf (op, a, b) =>
    pushU16BE (pushU16BE buf ((if op then 32768 else 0) + a)) b) ByteArray.empty

/-- Keep the bit-weight prefix. Put every later operation at the first level
of its kind (XOR even, product odd) at or after both operands, keep program
order within a level, and write each level as a length and its operand
registers. -/
def schedule (p : Program) : ByteArray × Nat × Nat := Id.run do
  let cut := p.bits.foldl max 0 + 1
  let mut depth : Array Nat := Array.replicate cut 0
  let mut levels : Array (Array (Nat × Nat × Nat)) := #[]
  for k in [cut - inputCount:p.ops.size] do
    let (op, a, b) := p.ops[k]!
    let mut d := max depth[a]! depth[b]!
    if d % 2 ≠ (if op then 1 else 0) then d := d + 1
    depth := depth.push d
    while levels.size ≤ d do levels := levels.push #[]
    levels := levels.modify d (·.push (inputCount + k, a, b))
  let mut tape := encode (p.ops.extract 0 (cut - inputCount))
  -- The register of each node: its own index below `cut`, then in level order.
  let mut slot : Array Nat := Array.range (inputCount + p.ops.size)
  let mut next := cut
  for level in levels do
    tape := pushU16BE tape (4 * level.size)
    for (i, a, b) in level do
      tape := pushU16BE (pushU16BE tape (regBase + slot[a]!)) (regBase + slot[b]!)
      slot := slot.set! i next
      next := next + 1
  return (tape, slot[p.constant]!, slot[p.matrix]!)

def compiled : Program × ByteArray × Nat × Nat :=
  let p := program
  let (tape, c, m) := schedule p
  (p, tape, c, m)

def tape : ByteArray := compiled.2.1

def plan : P3NativeOrdinary.Plan :=
  let (p, tape, c, m) := compiled
  { size := tape.size
    digest := (Dreggference.Evm.keccak256Word tape.data.toList).toNat
    n := inputCount
    first := 4 * (p.bits.foldl max 0 + 1 - inputCount)
    slots := inputCount + p.ops.size
    bits0 := p.bits[0]!
    bits1 := p.bits[32]!
    constantAt := c
    matrixAt := m }

def hex (b : ByteArray) : String :=
  let d := "0123456789abcdef".toList
  String.ofList (b.data.toList.flatMap fun x => [d[x.toNat / 16]!, d[x.toNat % 16]!])

/-- The tape and the fields a reader needs to run it, in the shape of the
`ordinaryTape` and `ordinaryFields` entries of `ExitP.json`: input count,
prefix bytes, registers, the two bit-weight blocks, constant and matrix. -/
def json : String :=
  let p := plan
  let fields := [p.n, p.first, p.slots, p.bits0, p.bits1, p.constantAt, p.matrixAt]
  "{\"ordinaryTape\":\"" ++ hex tape ++ "\",\"ordinaryFields\":[" ++
    ",".intercalate (fields.map toString) ++ "]}\n"

open Lean Elab Command in
/-- Compare `json` with the file `dreggference-p3` reads, and the tape's size
and digest with the published Sepolia book. -/
elab "#assert_pinned_tape " path:str : command => do
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let pinned ← IO.FS.readFile (dir / path.getString)
  let (got, p) ← liftTermElabM <| unsafe do
    let got ← Meta.evalExpr String (mkConst ``String) (mkConst ``json)
    let p ← Meta.evalExpr P3NativeOrdinary.Plan (mkConst ``P3NativeOrdinary.Plan) (mkConst ``plan)
    pure (got, p)
  unless p.size == 20656 &&
      p.digest == 0xe5084cd947eb44c5f3005efa9b9eba733cba6a23cc5d56a338da215fc47cae75 do
    throwError "the ordinary tape is not the published Sepolia book"
  unless got == pinned do
    throwError "the ordinary tape file differs from the compiled tape"

#assert_pinned_tape "P3S03Ordinary.json"

end Dreggference.Evm.P3OrdinaryTape
