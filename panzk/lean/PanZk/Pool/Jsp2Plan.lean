-- SPDX-License-Identifier: AGPL-3.0-or-later
import Std.Data.TreeMap
import Std.Data.TreeSet

/-!
# Fixed sparse contractions of the JSP2 public word matrices

Compiles the public `WordAnd` matrices of the JSP2 Quarter descriptor (`encodeQuarter`) into
the register program `jsp2.bin`, whose length and Keccak `Dreggference.Evm.RowWord` pins.
Each record is `dst ^= (xor of lhs registers) * (xor of rhs registers)`.
Only the fixed program uses indices; no prover input selects a register. It is fixed by the
descriptor bytes, the construction order of the products below and the offline register
allocation in `serialize`.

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

/-- The program (`jsp2.bin`) and its live register count. The EVM program's register file is memory from `RowWord.base` on. -/
def program (raw : ByteArray) : Except String (ByteArray × Nat) := do
  let ((), p) ← (compilePlan (← decode raw)).run {}
  serialize p.plan (2 ^ 15)

end PanZk.Pool.Jsp2Plan
