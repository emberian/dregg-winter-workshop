-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Surface.Tree
import SolanaLift.Surface.Opt
import SolanaLift.Surface.Sink
import SolanaLift.Surface.Expand
import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Which register for which variable

A graph coloring with coalescing (Briggs, Chaitin), and what to do when the registers do not suffice: read a word of
the input again instead of keeping it, or keep a value in the stack. Nothing here is assumed to be right: `T.alloc`
checks the result, and `T.opt` keeps a load that it is told to keep.
-/

namespace SolanaLift.Surface.Color
open Trjitt.Sbpf Std

set_option autoImplicit false

structure Graph where
  edges : HashMap Var (HashSet Var) := {}
  /-- Pairs that would like to be the same, with how much a copy between them costs. -/
  likes : HashMap (Var × Var) Nat := {}
  /-- How often a variable is read or written, a loop counting ten times. -/
  uses : HashMap Var Nat := {}
  /-- For the loads that a copy took the place of: the copy, its source, and how far the last read of the source is. -/
  copies : Array (Var × Var × Nat) := #[]
  /-- The last position at which a variable was read. -/
  last : HashMap Var Nat := {}
  pos : Nat := 0
  /-- Variables that must be in a register. -/
  pinned : HashSet Var := {}

abbrev M := StateM Graph

def edge (x y : Var) : M Unit := do
  if x != y then modify fun g => { g with
    edges := (g.edges.alter x fun s => some ((s.getD {}).insert y)).alter y fun s => some ((s.getD {}).insert x) }

def like (x y : Var) (w : Nat) : M Unit := do
  if x != y then modify fun g => { g with likes := g.likes.alter (min x y, max x y) fun n => some (n.getD 0 + w) }

def use (w : Nat) (x : Var) : M Unit := modify fun g => { g with uses := g.uses.alter x fun n => some (n.getD 0 + w) }

/-- Where each variable was last read, going forward; and the copies in the place of loads. -/
def order (isLoad : Var → Bool) : T → M Unit
  | .ins i k => do
    modify fun g =>
      let g := match i with
        | .mov y (.v x) => if isLoad y then { g with copies := g.copies.push (y, x, g.pos - g.last.getD x g.pos) } else g
        | _ => g
      { g with pos := g.pos + 1, last := (i.uses ++ i.dest.toList).foldl (fun l x => l.insert x g.pos) g.last }
    order isLoad k
  | .ite c t e => do
    modify fun g => { g with pos := g.pos + 1, last := c.uses.foldl (fun l x => l.insert x g.pos) g.last }
    order isLoad t; order isLoad e
  | .join b k => do order isLoad k; order isLoad b
  | .loop b => order isLoad b
  | _ => pure ()

/-- `n` registers must be free where `vs` are live. -/
def room (n : Nat) (vs : List Var) : M Unit := do
  for _ in [0:n] do
    let g ← get
    let z := 1000000000 + g.pos
    set { g with pos := g.pos + 1, pinned := g.pinned.insert z }
    edge z z
    for y in vs do edge z y
    for i in [0:n] do if i > 0 then edge z (z - i)

/-- The operand has to be fetched. -/
def far (slots : HashSet Var) : Opd → Nat
  | .v x => if slots.contains x then 1 else 0
  | .k c => if fits c then 0 else 1

/-- What is live at the start, with the edges of the graph put in as `Ins.code` wants them. -/
def scan (slots : HashSet Var) (w : Nat) : T → List (List Var) → M (List Var)
  | .ins i k, L => do
    let out ← scan slots w k L
    match i.dest with
    | some x =>
      if !out.contains x && i.idle then return out
      for y in out do
        match i with
        | .mov _ (.v z) => if y != z then edge x y
        | _ => edge x y
      edge x x
      match i with
      | .mov _ (.v z) => like x z w
      | .bin _ op a b =>
        let comm := op == .add || op == .mul || op == .and || op == .or || op == .xor
        if let .v z := a then like x z w
        if let .v z := b then
          if op != .lo32 then
            if comm then (match a with | .v _ => like x z w | .k c => if fits c then like x z w else edge x z)
            else if op == .sub && (match a with | .k c => fits c | _ => false) then like x z w
            else if a != .v z then edge x z
      | .sys _ _ as =>
        modify fun g => { g with pinned := as.foldl (fun s a => a.vars.foldl (·.insert ·) s) g.pinned }
      | _ => pure ()
    | none => pure ()
    let spots := addVars (addVars out i.uses) i.dest.toList
    match i with
    | .mov x a => if slots.contains x && far slots a > 0 then room 1 spots
    | .bin x _ a b => room ((if slots.contains x || !out.contains x then 1 else 0) + (if far slots b > 0 || (slots.contains x == false && far slots a > 0 && (match b with | .v _ => true | _ => false)) || b == .v x then 1 else 0)) spots
    | .ld x .. => if slots.contains x || !out.contains x then room 1 spots
    | .st _ _ _ a => if far slots a > 0 then room 1 spots
    | _ => pure ()
    for y in i.uses do use w y
    if let some x := i.dest then use w x
    if let .st _ b _ _ := i then modify fun g => { g with pinned := g.pinned.insert b }
    return i.live out
  | .ite c t e, L => do
    let a ← scan slots w t L
    let b ← scan slots w e L
    for y in c.uses do use w y
    let l := addVars (addVars a b) c.uses
    room (far slots c.a + far slots c.b) l
    return l
  | .jmp j, L => return L.getD j []
  | .join b k, L => do let l ← scan slots w b L; scan slots w k (l :: L)
  | .loop b, L => do
    let l := b.live (b.live (b.live ([] :: L) :: L) :: L)
    discard <| scan slots (10 * w) b (l :: L)
    return l
  | .acc z, _ => return if z then [vZ] else []
  | .fail _, _ => return []
  | .sure _ k, L => scan slots w k L

/-! ## What not to keep in a register

One pass from the end to the start, with what is live and when it is next read. Where more is live than there are
registers, the value whose next use is the farthest gives way: a word of the input is loaded again there, another value
goes to the stack. -/

/-- A live variable: the loads that can bring it back at its next uses, and how far the first of these is. -/
structure Next where
  x : Var
  again : List Var
  dist : Nat
  deriving Inhabited

structure Evict where
  keep : HashSet Var := {}
  slots : HashSet Var := {}

/-- Takes out of `l` what is too much; `must` stays. -/
partial def trim (must : List Var) (extra : Nat) (l : List Next) : StateM Evict (List Next) := do
  let s ← get
  let l := l.filter fun n => !s.slots.contains n.x
  if l.length + extra ≤ 10 then return l
  let can := l.filter fun n => n.x ≥ 3 && !must.contains n.x
  let far (l : List Next) : Option Next := l.foldl (fun b n => match b with | some m => if n.dist > m.dist then some n else b | none => some n) none
  let a := far (can.filter fun n => !n.again.isEmpty)
  let b := far (can.filter fun n => n.x < 1000000000 && n.again.isEmpty)
  -- a value of a computation costs two more instructions, a word of the input one
  let stack := match a, b with
    | some a, some b => decide (b.dist > 8 * a.dist + 40)
    | none, some _ => true
    | _, none => false
  if stack then
    let some b := b | return l
    set { s with slots := s.slots.insert b.x }
    trim must extra (l.filter fun n => n.x != b.x)
  else
    let some a := a | return l
    set { s with keep := a.again.foldl (·.insert ·) s.keep }
    trim must extra (l.filter fun n => n.x != a.x)

def both (a b : List Next) : List Next :=
  b.foldl (fun l n => match l.find? fun m => m.x == n.x with
    | some m => ⟨n.x, if m.again.isEmpty || n.again.isEmpty then [] else m.again ++ n.again, min m.dist n.dist⟩ :: l.filter fun k => k.x != n.x
    | none => n :: l) a

def reads (l : List Next) (vs : List Var) : List Next :=
  vs.foldl (fun l x => ⟨x, [], 0⟩ :: l.filter fun n => n.x != x) (l.map fun n => { n with dist := n.dist + 1 })

def _root_.SolanaLift.Surface.T.reads : T → Var → Bool
  | .ins i k, x => i.uses.contains x || k.reads x
  | .ite c t e, x => c.uses.contains x || t.reads x || e.reads x
  | .join b k, x => b.reads x || k.reads x
  | .loop b, x => b.reads x
  | .sure _ k, x => k.reads x
  | _, _ => false

def evict (isLoad : Var → Bool) : T → List (List Next) → StateM Evict (List Next)
  | .ins i k, L => do
    let out ← evict isLoad k L
    match i with
    | .mov y (.v x) =>
      if !(out.any fun n => n.x == y) then
        -- a load that `x` took the place of
        return if isLoad y then out.map fun n => if n.x == x then { n with again := [y] } else n else out
    | _ => pure ()
    let live := out.any fun n => some n.x == i.dest
    if !live && i.idle then return out
    let s ← get
    let slot (x : Var) : Bool := s.slots.contains x
    let extra := match i with
      | .bin x _ _ b => (if slot x || !live then 1 else 0) + far s.slots b
      | .ld x .. => if slot x || !live then 1 else 0
      | .st _ _ _ a | .mov _ a => far s.slots a
      | _ => 0
    -- after it, with the operand that the result must not overwrite
    let beside := match i with
      | .bin _ op a (.v z) => if op == Op.sub || op == Op.div || op == Op.mod || op == Op.lsh || op == Op.rsh then (if a != Opd.v z then [z] else []) else []
      | _ => []
    let at_ := beside.foldl (fun l x => if l.any fun n => n.x == x then l else ⟨x, [], 0⟩ :: l) out
    let at_ ← trim (i.uses ++ i.dest.toList) extra at_
    let back := (at_.filter fun n => some n.x != i.dest && (out.any fun m => m.x == n.x))
    trim (i.uses) 0 (reads back i.uses)
  | .ite c t e, L => do
    let a ← evict isLoad t L
    let b ← evict isLoad e L
    let s ← get
    trim c.uses (far s.slots c.a + far s.slots c.b) (reads (both a b) c.uses)
  | .jmp j, L => return L.getD j []
  | .join b k, L => do let l ← evict isLoad b L; evict isLoad k (l :: L)
  | .loop b, L => do
    let l := (b.live (b.live (b.live ([] :: L.map (·.map (·.x))) :: L.map (·.map (·.x))) :: L.map (·.map (·.x)))).map fun x =>
      -- what the body does not read can be brought back after the loop
      match (if (b.reads x) then none else L.findSome? fun l => l.find? fun n => n.x == x) with
      | some n => { n with dist := n.dist + 50 }
      | none => (⟨x, [], 0⟩ : Next)
    let l ← trim [] 1 l
    discard <| evict isLoad b (l :: L)
    return l
  | .acc z, _ => return if z then [⟨vZ, [], 0⟩] else []
  | .fail _, _ => return []
  | .sure _ k, L => evict isLoad k L

structure Out where
  color : HashMap Var Nat
  /-- A variable for which there was none. -/
  stuck : List Var

/-- Union-find without ranks. -/
partial def root (p : HashMap Var Var) (x : Var) : Var :=
  match p[x]? with
  | some y => if y == x then x else root p y
  | none => x

partial def color (g : Graph) (slots : HashSet Var) (apart : HashSet Var := {}) : Out := Id.run do
  let K := 10
  let fixed : HashMap Var Nat := HashMap.ofList [(vIn, 1), (vZ, 0), (vFp, 10)]
  let mut adj : HashMap Var (HashSet Var) := {}
  for (x, s) in g.edges do
    if !slots.contains x then
      adj := adj.insert x (s.fold (fun t y => if y != x && !slots.contains y then t.insert y else t) {})
  -- coalescing
  let mut par : HashMap Var Var := {}
  let ls := (g.likes.toArray.qsort fun a b => a.2 > b.2 || (a.2 == b.2 && (a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 < b.1.2))))
  for ((x, y), _) in ls do
    if slots.contains x || slots.contains y || apart.contains x || apart.contains y then continue
    let x := root par x
    let y := root par y
    if x == y then continue
    let (x, y) := if y < 3 then (y, x) else (x, y)
    if y < 3 then continue
    let ax := adj.getD x {}
    let ay := adj.getD y {}
    if ax.contains y || (x == 2) then continue
    -- Briggs: the merged node has fewer than K neighbours of high degree
    let mut high := 0
    for z in ax.fold (fun s z => s.insert z) ay do
      let d := (adj.getD z {}).size - (if ax.contains z && ay.contains z then 1 else 0)
      if d ≥ K || z < 3 then high := high + 1
    -- George, for a fixed node
    let george := ay.all fun z => ax.contains z || (adj.getD z {}).size < K || z < 3
    if (x ≥ 3 && high < K) || (x < 3 && george) then
      par := par.insert y x
      for z in ay do
        adj := (adj.alter z fun s => some (((s.getD {}).erase y).insert x)).alter x fun s => some ((s.getD {}).insert z)
      adj := adj.erase y
  -- simplify
  let mut deg : HashMap Var Nat := {}
  for (x, s) in adj do deg := deg.insert x s.size
  let mut left := (adj.toArray.map (·.1)).qsort (· < ·) |>.filter (· ≥ 3)
  let mut gone : HashSet Var := {}
  let mut stack : Array Var := #[]
  while left.size > 0 do
    let mut rest := #[]
    let mut any := false
    for x in left do
      if deg.getD x 0 < K then
        any := true
        gone := gone.insert x; stack := stack.push x
        for z in adj.getD x {} do deg := deg.insert z (deg.getD z 0 - 1)
      else rest := rest.push x
    if !any then
      -- optimistic: the node of the highest degree, and see
      let mut b := rest[0]!
      for x in rest do if deg.getD x 0 > deg.getD b 0 then b := x
      gone := gone.insert b; stack := stack.push b
      for z in adj.getD b {} do deg := deg.insert z (deg.getD z 0 - 1)
      rest := rest.filter (· != b)
    left := rest
  -- select
  let mut friends : HashMap Var (Array Var) := {}
  for ((p, q), _) in ls do
    let p := root par p
    let q := root par q
    if p != q then friends := (friends.alter p fun a => some ((a.getD #[]).push q)).alter q fun a => some ((a.getD #[]).push p)
  let mut col := fixed
  let mut stuck := []
  for x in stack.reverse do
    let mut used : HashSet Nat := {}
    for z in adj.getD x {} do if let some c := col[z]? then used := used.insert c
    -- the color of a node that would like to be the same
    let mut pick : Option Nat := none
    for q in friends.getD x #[] do
      if pick.isNone then
        if let some c := col[q]? then
          if c < 10 && !used.contains c then pick := some c
    if pick.isNone then pick := ([6, 7, 8, 9, 5, 4, 3, 2, 1, 0] : List Nat).find? fun c => !used.contains c
    match pick with
    | some c => col := col.insert x c
    | none => stuck := x :: stuck
  let mut out := col
  for (x, _) in g.edges do
    if let some c := col[root par x]? then out := out.insert x c
  -- a stuck node stands for all it was merged with
  let st := g.edges.toList.filterMap fun (x, _) => if stuck.contains (root par x) then some x else none
  return ⟨out, if stuck.isEmpty then [] else st⟩

/-- Where a merged variable has no color, its parts may have one each. -/
def recolor (g : Graph) (slots : HashSet Var) : Nat → HashSet Var → Out
  | 0, a => color g slots a
  | n + 1, a =>
    let o := color g slots a
    let b := o.stuck.foldl (·.insert ·) a
    if o.stuck.isEmpty || b.size == a.size then o else recolor g slots n b

def graph (slots : HashSet Var) (isLoad : Var → Bool) (t : T) : Graph :=
  let g := (order isLoad t |>.run {}).2
  let (l, g) := (scan slots 1 t []).run g
  (do for x in l do for y in l do edge x y : M Unit).run g |>.2

def allocOf (o : Out) (slots : HashMap Var Nat) : Alloc := fun x =>
  match slots[x]? with
  | some i => .slot i
  | none => .reg (.ofNat (o.color.getD x 0))

/-- The colors of the stack words: variables that are never needed at once share one. -/
def slotsOf (g : Graph) (s : HashSet Var) : HashMap Var Nat := Id.run do
  let mut m : HashMap Var Nat := {}
  for x in s.toArray.qsort (· < ·) do
    let used := (g.edges.getD x {}).fold (fun u y => match m[y]? with | some c => u.insert c | none => u) ({} : HashSet Nat)
    m := m.insert x (((List.range 400).find? fun c => !used.contains c).getD 0)
  return m

end SolanaLift.Surface.Color
