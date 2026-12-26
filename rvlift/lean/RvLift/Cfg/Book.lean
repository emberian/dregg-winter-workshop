-- SPDX-License-Identifier: AGPL-3.0-or-later
import RvLift.Cfg.Superblock

/-!
The book has two views. The backend consumes one SLBC and the link ports
per region. The semantic checker consumes the same blocks as instruction
lists. A Visit describes one block including its selected arm, or one
architectural instruction at a legal halfword entry. Consecutive IO
microsteps make one such visit, on completion of the call.
-/
namespace RvLift.Cfg
open RvLift.Isa RvLift.Run

structure CfgBook where
  elf : Elf
  text : List TextRow
  fetch : Std.HashMap Word TextRow
  blocks : Array Superblock
  hot : Std.HashMap Word Nat
  nets : Array Net

def executable (s : Segment) : Bool :=
  s.flags &&& Elf.PF_X != 0 && s.flags &&& Elf.PF_W == 0

def parcelRow (e : Elf) (s : Segment) (j : Nat) : Option TextRow :=
  let lo := s.vaddr.toNat
  let pos := lo + lo%2 + 2*j
  let pc := BitVec.ofNat 64 pos
  match decodeWord (e.codeWord pc) with
  | none => none
  | some (ins,len) =>
    if pos + len.toNat ≤ lo + s.memsz.toNat then some ⟨pc,ins,len⟩ else none

def segmentText (e : Elf) (s : Segment) : List TextRow :=
  if executable s then
    (List.range ((s.memsz.toNat + 1) / 2)).filterMap (parcelRow e s)
  else []

def textOf (e : Elf) : List TextRow :=
  (e.segments.flatMap (segmentText e)).mergeSort (fun x y => x.pc ≤ y.pc)

def textIndex (text : List TextRow) : Std.HashMap Word TextRow :=
  text.foldl (fun (m : Std.HashMap Word TextRow) r => m.insert r.pc r) ∅

def partitionElf (e : Elf) : CfgBook :=
  let text := textOf e
  let blocks := blocksOf e.entry.toBitVec text
  let fetch := textIndex text
  let hot := (Array.range blocks.size).foldl (fun (m : Std.HashMap Word Nat) i =>
    match blocks[i]? with | some b => m.insert b.leader i | none => m) ∅
  ⟨e, text, fetch, blocks, hot, (blocks.map Superblock.compile).push R_step⟩

inductive Visit where
  | fast (index : Nat) (taken : Bool)
  | one (pc : Word)
  deriving Repr

def Visit.rows (book : CfgBook) : Visit → Option (List TextRow)
  | .one pc => book.fetch[pc]?.map (fun t => [t])
  | .fast i taken => do
    let b ← book.blocks[i]?
    match b.fork with
    | none => return b.body
    | some d => return b.body ++ (if taken then d.right else d.left)

/-- Use the tail-recursive traversal even for long guest loops. -/
def expand (book : CfgBook) (vs : List Visit) : Option (List TextRow) :=
  (vs.mapM (Visit.rows book)).map List.flatten

theorem expand_cons (book : CfgBook) (v : Visit) (vs : List Visit) :
    expand book (v :: vs) = (do return (← v.rows book) ++ (← expand book vs)) := by
  unfold expand
  rw [List.mapM_cons]
  cases v.rows book <;> cases vs.mapM (Visit.rows book) <;> rfl

def checksFetch (t : TextRow) (s : IState) : Bool :=
  s.status == .running && alignedU s.pc && t.pc == s.pc.toBitVec &&
    decodeWord (fetchI s).toBitVec == some (t.ins, t.len)

def replay : List TextRow → IState → Option IState
  | [], s => some s
  | r :: rs, s =>
    if checksFetch r s then replay rs (execI ⟨r.len⟩ r.ins s) else none

def accepts (book : CfgBook) (input output : List UInt8) (vs : List Visit) : Bool :=
  match expand book vs with
  | none => false
  | some rows =>
    match replay rows (book.elf.initI input) with
    | none => false
    | some t => t.status == .halted 0 && t.output.toList == output

end RvLift.Cfg
