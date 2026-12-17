import Dsig.Compiler.SlabKey
import Std.Data.HashMap

/-!
# `Dsig.Compiler.SlabMerge` — merging repeated computations, with a certificate

A circuit assembled from parts computes some values more than once: two transfers by one sender
each derive the sender's balance slot from the same address words, with the same rows and the
same hash calls on fresh words. `mergeCircuit` finds such repeats and returns the circuit with
each repeated word held once, together with a `SlabKey.Sim` from the result to the input.

The pass is a search and is not trusted. What is checked is its certificate:
`SlabKey.simCheck (Circuit.key (mergeCircuit c).1) (Circuit.key c) (mergeCircuit c).2`, and by `simCheck_sound` a
checked certificate means every proof under the merged key is a proof of the input key's
statement. So a wrong merge cannot make a false statement provable. It can make a true one
unprovable: sending two words that differ in some satisfying witness to one word leaves that
witness without an image. The pass merges only where that cannot happen:

* a row that says two words are equal (`copyOf`: its product side is zero and its `c` side is
  the two words), which are then equal in every satisfying witness;
* two rows that determine a word the same way (`defined`: the word occurs once, unshifted, in the
  row's `c` side and nowhere else in the row; the rest of the row is identical after the merges
  so far), whose two words are then equal in every satisfying witness;
* two call instances of one coprocessor name and parameters on the same input words, whose
  outputs are equal when the coprocessor's outputs are a function of its inputs (Keccak-f and
  the other coprocessors `SlabRun.FnOk` covers). For a coprocessor that is a relation and not a
  function, do not run this pass.

That argument is not a Lean theorem here: the certificate covers the direction the protocol
needs for admission, and a prover that finds a witness of the merged circuit has shown the
other for its instance. Rows are visited in order and the visit repeats until nothing changes
(a hash chain needs one visit per link), at most `rounds` times.

A circuit with lookup tables or uniform blocks is returned unchanged with an empty certificate.
Words left unread by the merge are still words of the result; `SlabCall.Circuit.compact` drops
them.
-/

namespace Dsig.Compiler.SlabMerge

open Dsig.Compiler.SlabCircuit Dsig.Compiler.SlabCall Dsig.Compiler.SlabKey

set_option autoImplicit false

/-- A linear form as numbers, appended to `acc`: an injective code for hashing. -/
def linCode (l : SlabLin) (acc : Array Nat) : Array Nat :=
  l.terms.foldl (fun acc t => (acc.push t.1).push (t.2.toPair.1.toNat + 256 * t.2.toPair.2.toNat))
    ((acc.push l.constWord.toNat).push l.terms.length)

def rowCode (r : SlabAndRow) : Array Nat := linCode r.c (linCode r.b (linCode r.a #[]))

def mulCode (r : SlabMul64Row) : Array Nat :=
  linCode r.hi (linCode r.lo (linCode r.rhs (linCode r.lhs #[])))

/-- The representative of word `i`: links go to smaller indices, so the walk ends. -/
def find (rep : Array Nat) (i : Nat) : Nat := Id.run do
  let mut j := i
  for _ in [0:rep.size] do
    let p := rep.getD j j
    if p == j then return j
    j := p
  return j

/-- Point the larger of two representatives at the smaller. -/
def union (rep : Array Nat) (a b : Nat) : Array Nat :=
  let a := find rep a
  let b := find rep b
  if a == b then rep else if a < b then rep.setIfInBounds b a else rep.setIfInBounds a b

/-- The word a row determines and the rest of its `c` side: the largest word that occurs once,
unshifted, in `c` and nowhere else in the row. -/
def defined (r : SlabAndRow) : Option (Nat × SlabLin) :=
  let inAB (d : Nat) : Bool := r.a.terms.any (·.1 == d) || r.b.terms.any (·.1 == d)
  let cands := r.c.terms.filter fun t =>
    t.2 == SlabShiftOp.id && (r.c.terms.filter (·.1 == t.1)).length == 1 && !inAB t.1
  match cands.foldl (fun best t => match best with
      | none => some t.1
      | some b => some (max b t.1)) (none : Option Nat) with
  | none => none
  | some d => some (d, ⟨r.c.constWord, r.c.terms.filter (·.1 != d)⟩)

/-- The word a row equates its determined word with: the row's product side is zero and the
rest of its `c` side is one unshifted word. -/
def copyOf (r : SlabAndRow) (c' : SlabLin) : Option Nat :=
  let zero (l : SlabLin) : Bool := l.terms.isEmpty && l.constWord == 0
  if (zero r.a || zero r.b) && c'.constWord == 0 then
    match c'.terms with
    | [(y, .id)] => some y
    | _ => none
  else none

/-- One visit of the rows: merge the two words of a row that says they are equal, and the words
of rows that determine them the same way. -/
def rowPass (rows : Array SlabAndRow) (rep : Array Nat) : Array Nat × Bool := Id.run do
  let mut rep := rep
  let mut seen : Std.HashMap (Array Nat) Nat := {}
  let mut changed := false
  for r in rows do
    let cur := rep
    let r' := renRow (find cur) r
    match defined r' with
    | none => pure ()
    | some (d, c') =>
      match copyOf r' c' with
      | some y =>
        -- The row says `d = y`.
        if find rep y != find rep d then
          rep := union rep y d
          changed := true
      | none =>
        let code := linCode c' (linCode r'.b (linCode r'.a #[]))
        match seen[code]? with
        | none => seen := seen.insert code d
        | some d0 =>
          if find rep d0 != find rep d then
            rep := union rep d0 d
            changed := true
  return (rep, changed)

/-- One visit of the calls: merge the outputs of instances with one name, parameters and inputs. -/
def callPass (calls : List CallBlock) (rep : Array Nat) : Array Nat × Bool := Id.run do
  let mut rep := rep
  let mut seen : Std.HashMap (String × List UInt8 × List Nat) (List Nat) := {}
  let mut changed := false
  for b in calls do
    for f in b.families do
      for r in [0:f.count] do
        let ins := (f.inWords r).map (find rep)
        let outs := (f.outWords r).map (find rep)
        match seen[(b.co.tag, b.co.params, ins)]? with
        | none => seen := seen.insert (b.co.tag, b.co.params, ins) outs
        | some outs0 =>
          for (x, y) in outs.zip outs0 do
            if find rep x != find rep y then
              rep := union rep x y
              changed := true
  return (rep, changed)

/-- How many times the rows and calls are visited at most. -/
def rounds : Nat := 256

/-- The circuit with repeated computations held once, and the simulation from it to `c`. -/
def mergeCircuit (c : Circuit) : Circuit × Sim := Id.run do
  if !(c.base.shoutTables.isEmpty && c.base.shoutReads.isEmpty && c.base.blocks.isEmpty) then
    return (c, ⟨#[], #[], #[], #[]⟩)
  let n := c.base.numWords
  let rows := c.base.andRows.toArray
  let mut rep := Array.range n
  for _ in [0:rounds] do
    let (rep1, ch1) := rowPass rows rep
    let (rep2, ch2) := callPass c.calls rep1
    rep := (Array.range n).map (find rep2)
    if !(ch1 || ch2) then break
  -- Representatives keep their order.
  let mut rank : Array Nat := Array.replicate n 0
  let mut next := 0
  for i in [0:n] do
    if rep.getD i i == i then
      rank := rank.setIfInBounds i next
      next := next + 1
  let word : Array Nat := (Array.range n).map fun i => rank.getD (rep.getD i i) 0
  let s : Nat → Nat := fun i => word.getD i 0
  -- AND rows, each distinct row once.
  let mut outRows : Array SlabAndRow := #[]
  let mut rowAt : Std.HashMap (Array Nat) Nat := {}
  let mut rowMap : Array Nat := #[]
  for r in rows do
    let r' := renRow s r
    let code := rowCode r'
    match rowAt[code]? with
    | some i => rowMap := rowMap.push i
    | none =>
      rowAt := rowAt.insert code outRows.size
      rowMap := rowMap.push outRows.size
      outRows := outRows.push r'
  -- Multiplication rows likewise.
  let mut outMuls : Array SlabMul64Row := #[]
  let mut mulAt : Std.HashMap (Array Nat) Nat := {}
  let mut mulMap : Array Nat := #[]
  for r in c.base.mulRows do
    let r' := renMul s r
    let code := mulCode r'
    match mulAt[code]? with
    | some i => mulMap := mulMap.push i
    | none =>
      mulAt := mulAt.insert code outMuls.size
      mulMap := mulMap.push outMuls.size
      outMuls := outMuls.push r'
  -- Calls: per block, each distinct instance once.
  let mut outCalls : Array CallBlock := #[]
  let mut callMap : Array (Nat × Nat × Nat) := #[]
  for b in c.calls do
    let bi := outCalls.size
    let mut fams : Array Family := #[]
    let mut famAt : Std.HashMap (List Nat × List Nat) Nat := {}
    for f in b.families do
      for r in [0:f.count] do
        let ins := (f.inWords r).map s
        let outs := (f.outWords r).map s
        match famAt[(ins, outs)]? with
        | some i => callMap := callMap.push (bi, i, 0)
        | none =>
          famAt := famAt.insert (ins, outs) fams.size
          callMap := callMap.push (bi, fams.size, 0)
          fams := fams.push (Family.one ins outs)
    outCalls := outCalls.push ⟨b.co, fams.toList⟩
  let base : SlabCircuit :=
    { numWords := next, pubIoWords := c.base.pubIoWords.map s, andRows := outRows.toList,
      mulRows := outMuls.toList }
  return (⟨base, outCalls.toList⟩, ⟨word, rowMap, mulMap, callMap⟩)

/-! ## A small case

`SlabKey.Small.twice` computes `w0 & w1` into two words; the pass holds it once and its
certificate checks. -/

def twiceCircuit : Circuit := ⟨SlabKey.Small.twice.base, []⟩

#guard simCheck (Circuit.key (mergeCircuit twiceCircuit).1) (Circuit.key twiceCircuit) (mergeCircuit twiceCircuit).2
#guard (mergeCircuit twiceCircuit).1.base.numWords == 3
#guard (mergeCircuit twiceCircuit).1.base.andRows.length == 2

/-- Word 2 is said to equal word 0, then both `w0 & w1` and `w2 & w1` are computed. -/
def copyCircuit : Circuit :=
  ⟨{ numWords := 5, pubIoWords := [0, 1],
     andRows := [SlabAndRow.eqLin (SlabLin.word 2) (SlabLin.word 0), SlabKey.Small.andRow 0 1 3,
       SlabKey.Small.andRow 2 1 4] }, []⟩

#guard simCheck (Circuit.key (mergeCircuit copyCircuit).1) (Circuit.key copyCircuit) (mergeCircuit copyCircuit).2
#guard (mergeCircuit copyCircuit).1.base.numWords == 3

end Dsig.Compiler.SlabMerge
