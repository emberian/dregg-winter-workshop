-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Std.Data.TreeMap
import Std.Data.TreeSet

/-!
# Fixed sparse contractions of the JSP2 public word matrices

Compiles the public `WordAnd` matrices of the JSP2 Quarter descriptor (`encodeQuarter`) into
the two register programs that `dsig-solana-wire/src/row_bank/word/jsp2.bin` and
`jsp2_sbf.bin` hold. Each record is `dst ^= (xor of lhs registers) * (xor of rhs registers)`.
Only the fixed program uses indices; no prover input selects a register.

The first program (`plan`) is the one whose length and Keccak `Dreggference.Evm.RowWord` pins.
The second (`sbf`, at most `sbfRegisterLimit` live registers) is included by
`dsig_solana_wire::row_bank::word`. Both are fixed by the descriptor bytes, the construction
order of the products below and the offline register allocation in `serialize`.

Values that the construction sorts or uses as map keys are `PV`: naturals and tuples, ordered
as naturals numerically and tuples lexicographically (a proper prefix first).
-/
namespace PanZk.Pool.Jsp2Plan

inductive PV where
  | n : Nat → PV
  | t : List PV → PV
  deriving Inhabited, Repr

mutual
partial def PV.cmp : PV → PV → Ordering
  | .n a, .n b => compare a b
  | .t xs, .t ys => PV.lex xs ys
  | .n _, .t _ => .lt
  | .t _, .n _ => .gt
partial def PV.lex : List PV → List PV → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | x :: xs, y :: ys => match PV.cmp x y with
    | .eq => PV.lex xs ys
    | o => o
end

instance : Ord PV := ⟨PV.cmp⟩
instance : BEq PV := ⟨fun a b => PV.cmp a b == .eq⟩

local instance {α β : Type} [Ord α] [Ord β] : Ord (α × β) := lexOrd

abbrev PSet := Std.TreeSet PV compare
abbrev PMap (β : Type) := Std.TreeMap PV β compare

def PV.nat! : PV → Nat
  | .n k => k
  | _ => panic! "expected a natural"

def PV.items : PV → List PV
  | .t xs => xs
  | v => [v]

def pair (a b : Nat) : PV := .t [.n a, .n b]

def PSet.xor (s d : PSet) : PSet :=
  d.foldl (fun acc v => if acc.contains v then acc.erase v else acc.insert v) s

/-! ## Descriptor decoding -/

def u8 (b : ByteArray) (i : Nat) : Nat := (b.get! i).toNat
def u32 (b : ByteArray) (i : Nat) : Nat :=
  (List.range 4).foldl (fun acc k => acc + (u8 b (i + k) <<< (8 * k))) 0
def u64 (b : ByteArray) (i : Nat) : Nat :=
  (List.range 8).foldl (fun acc k => acc + (u8 b (i + k) <<< (8 * k))) 0

structure Matrices where
  /-- `(side, constant)` to the rows it is added to. -/
  constants : PMap PSet
  /-- `(side, tag, amount)` to the `(row, word)` incidences of odd multiplicity. -/
  matrix : PMap PSet

/-- Decode the SLBC row block that follows the 42 five-state and 6 three-state port tables
(25 little-endian 32-bit words per state). -/
def decode (raw : ByteArray) : Except String Matrices := do
  unless (raw.extract 0 4).toList == "JSP2".toUTF8.toList do throw "not a JSP2 descriptor"
  let b := raw.extract (4 + (42 * 5 + 6 * 3) * 100) raw.size
  unless (b.extract 0 4).toList == "SLBC".toUTF8.toList do throw "missing SLBC block"
  unless (List.range 7).map (fun k => u32 b (4 + 4 * k)) == [1, 6176, 44, 2195, 0, 0, 0] do
    throw "unexpected SLBC header"
  unless (List.range 44).map (fun k => u32 b (32 + 4 * k)) == List.range 44 do
    throw "unexpected SLBC public layout"
  let mut pos := 208
  let mut constants : PMap PSet := {}
  let mut matrix : PMap PSet := {}
  for row in [0:2195] do
    for side in [0:3] do
      let c := u64 b pos
      let n := u32 b (pos + 8)
      pos := pos + 12
      if c ≠ 0 then
        let key := pair side c
        constants := constants.insert key ((constants.getD key {}).insert (.n row))
      for _ in [0:n] do
        let word := u32 b pos
        let tag := u8 b (pos + 4)
        let amount := u8 b (pos + 5)
        unless word < 6176 do throw "word index out of range"
        pos := pos + 6
        let key : PV := .t [.n side, .n tag, .n amount]
        matrix := matrix.insert key (PSet.xor (matrix.getD key {}) (({} : PSet).insert (pair row word)))
  unless pos == b.size do throw "trailing SLBC bytes"
  return { constants, matrix }

/-! ## Product construction -/

structure St where
  plan : Array (Nat × List Nat × List Nat) := #[]
  nreg : Nat := 456

abbrev M := StateT St (Except String)

def new : M Nat := modifyGet fun s => (s.nreg, { s with nreg := s.nreg + 1 })

def mul (lhs rhs : List Nat) (dst : Option Nat := none) : M Nat := do
  let d ← match dst with
    | some d => pure d
    | none => new
  modify fun s => { s with plan := s.plan.push (d, lhs, rhs) }
  return d

/-- Python's `k = j + (±n) // 8`, then `k % 8` for rotations. -/
def byteTarget (tag n j : Nat) : Int :=
  let k : Int := (j : Int) + (if tag == 1 then -((n : Int) / 8) else (n : Int) / 8)
  if tag == 5 then k % 8 else k

/-- Distinct `(tag, amount)` pairs of the matrix, in order. -/
def shiftOps (m : Matrices) : List (Nat × Nat) :=
  let s : PSet := m.matrix.foldl (fun acc k _ => match k.items with
    | [_, tag, amount] => acc.insert (pair tag.nat! amount.nat!)
    | _ => acc) {}
  s.toList.map fun p => match p.items with
    | [a, b] => (a.nat!, b.nat!)
    | _ => (0, 0)

def shifts (ops : List (Nat × Nat)) : M (Std.TreeMap (Nat × Nat) (List Nat) compare) := do
  let mut out : Std.TreeMap (Nat × Nat) (List Nat) compare := {}
  -- Byte moves share the equality over the three low destination bits.
  let low ← new
  for j in [0:8] do
    discard <| mul [424 + j] [432 + j] (some low)
  for (tag, n) in ops do
    if tag == 3 && n == 63 then
      out := out.insert (tag, n) [72 + 63]
      continue
    let hi ← new
    if (tag, n) == (1, 1) then
      for j in [1:64] do
        discard <| mul [8 + j] [72 + j - 1] (some hi)
      out := out.insert (tag, n) [hi]
      continue
    if (tag, n) == (2, 63) then
      out := out.insert (tag, n) [← mul [8] [72 + 63]]
      continue
    if !([0, 1, 2, 5].contains tag && n % 8 == 0) then
      throw s!"unexpected shift {tag} {n}"
    for j in [0:8] do
      let k := byteTarget tag n j
      if 0 ≤ k && k < 8 then
        discard <| mul [440 + j] [448 + k.toNat] (some hi)
    out := out.insert (tag, n) [← mul [low] [hi]]
  return out

/-- Append to an insertion-ordered association list. -/
def push {α β : Type} [BEq α] (l : List (α × List β)) (k : α) (v : β) : List (α × List β) :=
  if l.any (·.1 == k) then l.map fun (k', vs) => if k' == k then (k', vs ++ [v]) else (k', vs)
  else l ++ [(k, [v])]

def finish (cside wside : List Nat) : M Unit := do
  for (dst, s) in [(1, cside), (2, wside)] do
    let (a, b, c) := (s[0]!, s[1]!, s[2]!)
    let tmp ← mul [c] [6]
    let tmp2 ← mul [b, tmp] [6]
    discard <| mul [a, tmp2] [7] (some dst)

def entries (s : PSet) : List (Nat × Nat) :=
  s.toList.map fun p => match p.items with
    | [a, b] => (a.nat!, b.nat!)
    | _ => (0, 0)

def keyNats (k : PV) : List Nat := k.items.map PV.nat!

def bitsOf (c : Nat) : List Nat := (List.range 64).filter (fun j => (c >>> j) % 2 == 1) |>.map (8 + ·)

def compilePlan (m : Matrices) : M Unit := do
  let ops ← shifts (shiftOps m)
  -- Constant contributions share a bit sum and a high row weight.
  let cside ← [0, 1, 2].mapM fun _ => new
  for (key, rows) in m.constants.toList do
    let (side, c) := match keyNats key with
      | [s, c] => (s, c)
      | _ => (0, 0)
    let mut byHigh : List (Nat × List Nat) := []
    for r in rows.toList do
      let i := r.nat!
      byHigh := push byHigh (i >>> 6) (136 + i % 64)
    let scale ← new
    for (h, lows) in byHigh do
      discard <| mul [200 + h] lows (some scale)
    discard <| mul [scale] (bitsOf c) (some cside[side]!)
  -- Split both indices pos bits 3 and 6. The middle and high products admit sharing.
  let pairs := fun (x y : Nat) => ((List.range 8).flatMap fun i => (List.range 8).map fun j => (i, j)).mapM
    fun (i, j) => mul [x + i] [y + j]
  let low ← pairs 392 400
  let mid ← pairs 408 416
  let mut high : Std.TreeMap (Nat × Nat) Nat compare := {}
  let mut upper : Std.TreeMap ((Nat × Nat) × Nat) Nat compare := {}
  let wside ← [0, 1, 2].mapM fun _ => new
  for (key, es) in m.matrix.toList do
    let (side, tag, amount) := match keyNats key with
      | [s, t, a] => (s, t, a)
      | _ => (0, 0, 0)
    let mut grouped : List (Nat × List Nat) := []
    for (i, w) in entries es do
      let h := (i >>> 6, w >>> 6)
      let mm := (i &&& 56) + ((w >>> 3) &&& 7)
      if !high.contains h then
        high := high.insert h (← mul [200 + h.1] [264 + h.2])
      if !upper.contains (h, mm) then
        upper := upper.insert (h, mm) (← mul [high.getD h 0] [mid[mm]!])
      grouped := push grouped ((i &&& 7) * 8 + (w &&& 7)) (upper.getD (h, mm) 0)
    -- Combine low coordinates that select identical upper contributions.
    let mut equal : List (List Nat × List Nat) := []
    for (lo, group) in grouped do
      equal := push equal (group.mergeSort (· ≤ ·)) low[lo]!
    let total ← new
    for (group, lows) in equal do
      discard <| mul group lows (some total)
    discard <| mul [total] (ops.getD (tag, amount) []) (some wside[side]!)
  finish cside wside
  -- One upper product per distinct (high pair, middle coordinate) of the descriptor's incidences.
  let coords : Std.TreeSet ((Nat × Nat) × Nat) compare := m.matrix.toList.foldl (init := {})
    fun acc (_, es) => (entries es).foldl (init := acc) fun acc (i, w) =>
      acc.insert ((i >>> 6, w >>> 6), (i &&& 56) + ((w >>> 3) &&& 7))
  if upper.size != coords.size then
    throw s!"{upper.size} upper products for {coords.size} (high, middle) coordinates"
  if (← get).nreg ≥ 3000 then throw "too many virtual registers"

/-! ## Rank factorization -/

/-- A sparse F₂ matrix as a sum of outer products, one per pivot. The pivot minimizes
`|row| * |column|`, then the pair itself. Subtracting the outer product of the pivot column and
row clears both. -/
partial def rankPairs (edges : List (PV × PV)) : List (List PV × List PV) :=
  let rows : PMap PSet := edges.foldl (fun r (i, j) => r.insert i ((r.getD i {}).insert j)) {}
  let cols : PMap PSet := edges.foldl (fun c (i, j) => c.insert j ((c.getD j {}).insert i)) {}
  go rows cols []
where
  go (rows cols : PMap PSet) (acc : List (List PV × List PV)) : List (List PV × List PV) :=
    if rows.isEmpty then acc.reverse else
    let best : Option (Nat × PV × PV) := rows.foldl (fun best x ys => ys.foldl (fun best y =>
      let w := ys.size * (cols.getD y {}).size
      match best with
      | none => some (w, x, y)
      | some (bw, bx, by_) =>
        let o := match compare w bw with
          | .eq => (match PV.cmp x bx with | .eq => PV.cmp y by_ | o => o)
          | o => o
        if o == .lt then some (w, x, y) else best) best) none
    match best with
    | none => acc.reverse
    | some (_, x, y) =>
      let a := rows.getD x {}
      let b := cols.getD y {}
      let rows := b.foldl (fun r i =>
        let v := PSet.xor (r.getD i {}) a
        if v.isEmpty then r.erase i else r.insert i v) rows
      let cols := a.foldl (fun c j =>
        let v := PSet.xor (c.getD j {}) b
        if v.isEmpty then c.erase j else c.insert j v) cols
      go rows cols ((b.toList, a.toList) :: acc)

def dot (edges : List (Nat × Nat)) : M Nat := do
  let dst ← new
  for (lhs, rhs) in rankPairs (edges.map fun (a, b) => (.n a, .n b)) do
    discard <| mul (lhs.map PV.nat!) (rhs.map PV.nat!) (some dst)
  return dst

def sbfShifts (ops : List (Nat × Nat)) : M (Std.TreeMap (Nat × Nat) (List Nat) compare) := do
  -- Shift by one bit either stays inside a byte or crosses one byte boundary.
  -- Three equality factors instead of dotting all eight selectors.
  let equal := fun (x y : Nat) => do
    let factors := [1, 2, 4].map fun mask =>
      7 :: ([x, y].flatMap fun base => ((List.range 8).filter (fun j => j &&& mask != 0)).map (base + ·))
    let inner ← mul factors[0]! factors[1]!
    mul [inner] factors[2]!
  let low ← equal 424 432
  let carry ← dot ((List.range 7).map fun j => (440 + j + 1, 448 + j))
  let same ← equal 440 448
  let inc ← dot ((List.range 7).map fun j => (424 + j + 1, 432 + j))
  let shifted ← mul [inc] [same]
  discard <| mul [← mul [424] [439]] [carry] (some shifted)
  let last ← mul [439] [455]
  let top ← mul [8] [last]
  let lowCarry ← mul [low] [carry]
  let lowSame ← mul [low] [same]
  let mut out : Std.TreeMap (Nat × Nat) (List Nat) compare :=
    Std.TreeMap.ofList [((3, 63), [last]), ((2, 63), [top]), ((1, 1), [shifted]),
      ((1, 8), [lowCarry]), ((0, 0), [lowSame])]
  for (tag, n) in ops do
    if out.contains (tag, n) then continue
    if tag == 5 && out.contains (2, n) && out.contains (1, 64 - n) then
      out := out.insert (tag, n) (out.getD (2, n) [] ++ out.getD (1, 64 - n) [])
      continue
    if !([1, 2, 5].contains tag && n % 8 == 0) then
      throw s!"unexpected shift {tag} {n}"
    let hi ← new
    for j in [0:8] do
      let k := byteTarget tag n j
      if 0 ≤ k && k < 8 then
        discard <| mul [440 + j] [448 + k.toNat] (some hi)
    out := out.insert (tag, n) [← mul [low] [hi]]
  return out

/-- For fixed `x`, factor the active `(y, destination)` pairs; key each factor by the xor of
its `y` items and `x`, ready for the next pass with the axes exchanged. -/
def reduceAxis (terms : List ((PV × PV) × List PV)) : Except String (List ((PV × PV) × List PV)) := do
  let grouped : PMap (List (PV × PV)) := terms.foldl (fun g ((x, y), active) =>
    g.insert x (g.getD x [] ++ active.map (y, ·))) {}
  let mut out : List ((PV × PV) × List PV) := []
  let mut seen : PSet := {}
  for (x, edges) in grouped.toList do
    for (ys, active) in rankPairs edges do
      let mask : PSet := ys.foldl (fun m y => PSet.xor m (y.items.foldl (·.insert ·) {})) {}
      let key : PV := .t [.t mask.toList, x]
      if mask.isEmpty || seen.contains key then throw "degenerate factor"
      seen := seen.insert key
      out := out ++ [((.t mask.toList, x), active)]
  return out

def compileSbf (m : Matrices) : M Unit := do
  let ops ← sbfShifts (shiftOps m)
  let cside ← [0, 1, 2].mapM fun _ => new
  for (key, rows) in m.constants.toList do
    let (side, value) := match keyNats key with
      | [s, c] => (s, c)
      | _ => (0, 0)
    let v ← dot (rows.toList.map fun r => let i := r.nat!; (200 + (i >>> 6), 136 + i % 64))
    discard <| mul [v] (bitsOf value) (some cside[side]!)
  -- For each high row/word pair, factor its incidence matrix over middle pairs and
  -- destinations; a second pass combines high pairs that use identical sums of middle pairs.
  let mut terms0 : List ((PV × PV) × List PV) := []
  let mut index : PMap Nat := {}
  for (item, es) in m.matrix.toList do
    for (i, w) in entries es do
      if w ≥ 4096 then throw "the 13th word coordinate selects zero"
      let x : PV := .t [pair (i >>> 6) (w >>> 6)]
      let y : PV := .t [.n (328 + (i &&& 56) + ((w >>> 3) &&& 7))]
      let dst : PV := .t [item, .n (72 + (i &&& 7) * 8 + (w &&& 7))]
      let k : PV := .t [x, y]
      match index.get? k with
      | some p => terms0 := terms0.set p ((x, y), terms0[p]!.2 ++ [dst])
      | none =>
        index := index.insert k terms0.length
        terms0 := terms0 ++ [((x, y), [dst])]
  let terms ← reduceAxis (← reduceAxis terms0)
  let sorted := terms.toArray.qsort (fun a b => PV.cmp (.t [a.1.1, a.1.2]) (.t [b.1.1, b.1.2]) == .lt)
  let mut high : Std.TreeMap (Nat × Nat) Nat compare := {}
  let mut tail : PMap (List (Nat × Nat)) := {}
  for ((hs, ms), keys) in sorted.toList do
    let hl := hs.items.map fun h => match h.items with
      | [i, w] => (i.nat!, w.nat!)
      | _ => (0, 0)
    for h in hl do
      if !high.contains h then
        high := high.insert h (← mul [200 + h.1] [264 + h.2])
    let v ← mul (hl.map (high.getD · 0)) (ms.items.map PV.nat!)
    for k in keys do
      match k.items with
      | [item, l] => tail := tail.insert item (tail.getD item [] ++ [(l.nat!, v)])
      | _ => pure ()
  let wside ← [0, 1, 2].mapM fun _ => new
  for (item, edges) in tail.toList do
    let (side, tag, n) := match keyNats item with
      | [s, t, a] => (s, t, a)
      | _ => (0, 0, 0)
    let d ← dot edges
    discard <| mul [d] (ops.getD (tag, n) []) (some wside[side]!)
  finish cside wside

/-! ## Register allocation -/

/-- Allocate the physical register file offline. A dead argument can be overwritten by the
result of that product. The first write to a register assigns it; later writes xor into it.
Each word is little-endian `u16`; bit 15 marks the last argument of a sum, or an assigning
destination. -/
def serialize (plan : Array (Nat × List Nat × List Nat)) (limit : Nat) :
    Except String (ByteArray × Nat) := do
  let mut last : Std.TreeMap Nat Nat compare := {}
  for pc in [0:plan.size] do
    let (dst, x, y) := plan[pc]!
    for i in dst :: x ++ y do
      last := last.insert i pc
  let mut regs : Std.TreeMap Nat Nat compare := Std.TreeMap.ofList ((List.range 456).map fun i => (i, i))
  let mut free : Array Nat := #[]
  let mut size := 456
  let mut buf := ByteArray.empty
  let le := fun (buf : ByteArray) (v : Nat) => (buf.push (v % 256).toUInt8).push (v / 256).toUInt8
  for pc in [0:plan.size] do
    let (dst, x, y) := plan[pc]!
    let mut payload := ByteArray.empty
    for arg in [x, y] do
      if arg.isEmpty then throw "empty argument"
      for (i, j) in arg.zipIdx do
        let some r := regs.get? i | throw s!"register {i} read before assignment"
        payload := le payload (r ||| (if j + 1 == arg.length then 0x8000 else 0))
    let used : Std.TreeSet Nat compare := (x ++ y).foldl (·.insert ·) {}
    for i in used.toList do
      if last.getD i 0 == pc && i ≥ 8 && i != dst then
        free := free.push (regs.getD i 0)
        regs := regs.erase i
    let first := !regs.contains dst || dst == 1 || dst == 2
    if !regs.contains dst then
      if free.isEmpty then
        free := free.push size
        size := size + 1
      regs := regs.insert dst free.back!
      free := free.pop
    buf := le buf (regs.getD dst 0 ||| (if first then 0x8000 else 0))
    buf := buf ++ payload
  if size > limit then throw s!"{size} live registers exceed {limit}"
  return (buf, size)

/-- Registers the SBF program may use: `dsig_solana_wire::row_bank::word` sizes its scratch from
the program (one 40-byte field element per register) and stores each register's byte offset
`40 * r` in a `u16`. The EVM program's register file is memory from `RowWord.base` on. -/
def sbfRegisterLimit : Nat := 65535 / 40 + 1

/-- Both programs: `(jsp2.bin, jsp2_sbf.bin)`, each with its live register count. -/
def programs (raw : ByteArray) : Except String ((ByteArray × Nat) × (ByteArray × Nat)) := do
  let m ← decode raw
  let ((), p) ← (compilePlan m).run {}
  let ((), s) ← (compileSbf m).run {}
  let (plan, sbf) := (p.plan, s.plan)
  return (← serialize plan (2 ^ 15), ← serialize sbf sbfRegisterLimit)

end PanZk.Pool.Jsp2Plan
