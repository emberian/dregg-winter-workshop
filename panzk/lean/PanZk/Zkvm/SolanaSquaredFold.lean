-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentEmit
import PanZk.Zkvm.SemVmBookDigest
import PanZk.Zkvm.FpPcsLink
import PanZk.Zkvm.SolanaSquaredBook.Program

/-!
# Two consecutive batches of a SolanaSquared ledger as one proof

A state book whose run verifies two transparent proofs of the step book and ends in one statement: from the first's
root to the second's, of one instance. The verifier of a proof of it holds neither child proof.

**The children's verifier** is the transparent child book (`TransparentEmit.book`: every coprocessor run, the replay of the
duplex, the binding step and the `BinPcs` opening), built for the *shape* of a batch and for any statement. The words of
the statement that differ between two batches (`varying`) are absorbed unchecked where they occur: in the header, and among
the constants of the wiring run, whose program recovers their bits (`TransparentWiring.freeBits`). The two copies
of the book are relocated (`FpPcsLink.relocate`), each reading its own part of the heap.

**The fold** (`foldProg`, region 0) calls both copies and reads the statements from the words they absorbed. For each child
the wiring's words are the header's. The instance is the public one, both digests of claims are zero, the first child
starts at the public root before and the second where the first ends. The outputs are the number of actions and, child by
child, the digests of deposits and exits.

A child's other header words (the program's digest, the entry, the fuel limit, the outcome, the trace's shape, the
layout and the opening's parameters) are constants of the book, so a fold is of two batches of the one form it was
emitted for: the same items, one after another.
-/

namespace PanZk.Zkvm.SolanaSquared.Fold

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book (DW readD allocD sameD dwAt)

set_option autoImplicit false

/-! ## A statement's words

`SemVmProgram::statement_bytes`: the program's digest (6 words), the hash's domain and rounds, then `SemVmStatement::to_bytes`:
entry, two arguments, fuel limit, `pre_root` (4), `ret0`, `fuel_out`, outcome, `settled_root` (4), and the step book's
arguments (4) and outputs (13). -/

def preAt : Nat := 4
def ret0At : Nat := 8
def fuelAt : Nat := 9
def settledAt : Nat := 11
def instAt : Nat := 15
def outsAt : Nat := 19
def stWords : Nat := 32

/-- The words that differ between runs of one form, of a statement of `n` words: every one but the entry, the arguments, the fuel
limit and the outcome. A state book's statement has its arguments and outputs from word 15 on (`stWords` for the step book), and
another book's ends there. -/
def varying (n : Nat) : List Nat := (List.range n).filter fun i => preAt ≤ i && i != 10

/-- Where the entry record holds statement word `i`, from the record's first word (`sem_vm.rs` `pin_entry_statement`): the first
fifteen are where every book's entry has them, and in the step book's each output is beside its list cell. -/
def entryWord (i : Nat) : Nat :=
  if i < 4 then i + 1
  else if i < 8 then i - 4 + 8
  else if i = 8 then 5
  else if i = 9 then 6
  else if i = 10 then 7
  else if i < 15 then i - 11 + 16
  else if i < 19 then i - 15 + 24
  else 31 + 2 * (i - 19)

/-- Where a child's streams hold its statement: the absorbed word of statement word `0` in the header, and of each varying
word in the wiring run. -/
structure Places where
  header : Nat
  wiring : List (Nat × Nat)

/-! ## The fold -/

/-- The word at offset `off` of the stream that starts at cell `p`. -/
def wordM (p : W .u64) (off : Nat) : SemM (W .u64) := do
  let q ← addKW p (BitVec.ofNat 64 (off / 2))
  let c ← consReadW q.toConsPtr
  pure (if off % 2 = 0 then c.1 else c.2)

def fourM (f : Nat → SemM (W .u64)) (i : Nat) : SemM DW := do
  let a ← f i
  let b ← f (i + 1)
  let c ← f (i + 2)
  let d ← f (i + 3)
  pure ⟨a, b, c, d⟩

/-- Verify the child whose part of the heap starts at `base` with the copy of the verifier at region `region`, and
return where its absorbed words are. The child's own checks are on addresses below `2^32` from an even base. -/
def childM (region : Nat) (base desc : W .u64) : SemM (W .u64) := do
  let zero ← constW 0#64
  let odd ← bit0W base
  let even ← ~w odd
  requireW even
  let top ← constW 0x100000000#64
  requireLtW base top
  let r ← constW (BitVec.ofNat 64 region)
  let _ ← callW r desc zero [base]
  let d ← base +w desc
  let s ← consReadW d.toConsPtr
  base +w s.1

/-- A child's statement, its wiring's words the header's: the roots before and after, the instance and the outputs. -/
def statementM (at_ : Places) (p : W .u64) : SemM (DW × DW × DW × List (W .u64)) := do
  for (i, w) in at_.wiring do
    let a ← wordM p (at_.header + i)
    let b ← wordM p w
    requireEqW a b
  let st := fun i => wordM p (at_.header + i)
  let pre ← fourM st preAt
  let post ← fourM st settledAt
  let inst ← fourM st instAt
  let outs ← (List.range 13).mapM fun j => st (outsAt + j)
  pure (pre, post, inst, outs)

/-- `0`: carried are the root before and the instance. Cells `0` and `1`: each child's base and descriptor. -/
def foldProg (at_ : Places) (first second : Nat) : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let inst : DW := dwAt 6
  let zero ← constW 0#64
  let one ← constW 1#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let c₁ ← consReadW zero.toConsPtr
  let c₂ ← consReadW one.toConsPtr
  let p₁ ← childM first c₁.1 c₁.2
  let p₂ ← childM second c₂.1 c₂.2
  let (a, m, i₁, o₁) ← statementM at_ p₁
  let (m', b, i₂, o₂) ← statementM at_ p₂
  sameD a pre
  sameD m m'
  sameD i₁ inst
  sameD i₂ inst
  let out := fun (o : List (W .u64)) j => o.getD j zero
  -- Outputs of the step book: actions, then the digests of claims, deposits and exits.
  sameD ⟨out o₁ 1, out o₁ 2, out o₁ 3, out o₁ 4⟩ z
  sameD ⟨out o₂ 1, out o₂ 2, out o₂ 3, out o₂ 4⟩ z
  let acts ← out o₁ 0 +w out o₂ 0
  let root ← allocD b
  let mut l := zero
  for w in (acts :: (o₁.drop 5 ++ o₂.drop 5)).reverse do
    let c ← consAllocW w l
    l := c.fromConsPtr
  let ret ← consAllocW root.fromHashPtr l
  pure ret.fromConsPtr

/-- The public words: the instance; the actions, then for each child the digests of its deposits and of its exits. -/
def foldAbi : StateAbi := ⟨4, 17⟩

/-- The fold over the children's verifier `child`. -/
def foldBook (at_ : Places) (child : SemBook) : SemBook :=
  let n := child.srcs.length
  { name := "solana_squared_fold_v1", hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := SemM.regionC 0 "ssq_fold" 1 8 (foldProg at_ 1 (1 + n)) ::
      (FpPcsLink.relocate 1 child ++ FpPcsLink.relocate (1 + n) child) }

/-! ## Emission -/

/-- The steps of the verifier of a batch's transparent proof over `F`, from the shape of the batch in a directory. -/
structure Shape (F : Dsig.BinField.ChallengeField) where
  verifier : TransparentEmit.Steps F
  places : Places
  /-- The exports word the bits of the varying statement words start at. -/
  bitsAt : Nat
  /-- The statement's words. -/
  words : Nat

open PanZk.Zkvm.TransparentEmit in
/-- The steps of the verifier of a proof over `F` of the shape in `dir` (`panzk-zkvm` `solana_squared::fold::shape_files_of`
at that field), for any statement. -/
def shape (F : Dsig.BinField.ChallengeField) (dir : String) : IO (Shape F) := do
  let bad {α : Type} (s : String) : IO α := throw (IO.userError s)
  let shape := rows (← IO.FS.readFile s!"{dir}/shape.txt")
  let some [stAt, _] := shapeLine shape ["header", "statement"] | bad "shape.txt: expected header statement <first word> <count>"
  let some [words] := shapeLine shape ["statement_words"] | bad "shape.txt: expected statement_words <count>"
  -- One word of length and eight of the program come first.
  let header := stAt + 9
  let some seg := shape.find? fun r => r.take 2 == ["segment", "entry"] | bad "shape.txt: no entry segment"
  let some entry := (seg.getD 3 "").toNat? | bad "shape.txt: the entry segment has no offset"
  let runs := rows (← IO.FS.readFile s!"{dir}/runs.txt")
  let some wr := runs.find? fun r => r.getD 1 "" == "wiring" | bad "runs.txt: no wiring run"
  let some ps := (wr.drop 2).mapM parseNat | bad "runs.txt: bad wiring parameters"
  let some W := TransparentWiring.parse F.words ps | bad "runs.txt: the wiring family rejects its parameters"
  let cursors := (rows (← IO.FS.readFile s!"{dir}/cursors.txt")).filterMap parseCursor
  let some run := cursors[((wr.getD 0 "").toNat?).getD cursors.length]? | bad "cursors.txt: no wiring run"
  let some close := cursors.find? (·.name == "close") | bad "cursors.txt: no close line"
  -- Each varying word is one constant of the wiring.
  let mut free := []
  for i in varying words do
    match W.fixedWords.findIdx? (·.1 == entry / 64 + entryWord i) with
    | some k => free := free ++ [(i, k)]
    | none => bad s!"the wiring does not pin statement word {i}"
  unless W.fixedWords.all (fun (w, _) => (W.fixedWords.filter (·.1 == w)).length == 1) do bad "a word pinned twice"
  let B ← buildSteps F dir (fun i => (varying words).any fun j => header + j == i)
    fun fam ps => if fam == "wiring" then ps ++ close.epos :: free.map (·.2) else ps
  -- The run absorbs its index and the header's length before the header's words.
  let at_ : Places := ⟨header, free.map fun (i, k) => (i, run.cur.apos + 2 + W.valuePlace k)⟩
  return { verifier := B, places := at_, bitsAt := close.epos, words }

/-- `ssq-fold-emit <dir>`: from the shape of a batch's transparent proof in `dir`, the fold's state book, the digest that
names it in a statement (`digest.txt`) and the plans of a child's opening. -/
def emit (dir : String) : IO Unit := do
  let { verifier := P, places := at_, bitsAt, words } ← shape Dsig.BinField.bin320 dir
  unless words == stWords do throw (IO.userError s!"a statement of {words} words is not the step book's")
  let B ← P.withOpening
  let (child, _) ← B.checked
  let book := foldBook at_ child
  let regs := book.regions
  unless regs.all fun r => decide (SemVmLinks.RegionWF book r) do
    throw (IO.userError "the widths of the fold's ports do not agree")
  let bytes := encodeStateBook book foldAbi
  IO.FS.writeBinFile s!"{dir}/solana_squared_fold.semstate" bytes
  let digest := Dsig.Emit.turboShake256List bytes.data.toList SemVmBookDigest.bookDomain SemVmBookDigest.digestBytes
  IO.FS.writeFile s!"{dir}/digest.txt" (String.join (digest.map SemVmBookDigest.hexByte) ++ "\n")
  B.writePlans dir
  IO.println s!"fold: {book.srcs.length} regions, {at_.wiring.length} statement words of each child, bits from exports word {bitsAt}"

#assert_std_axioms foldProg foldBook shape emit

end PanZk.Zkvm.SolanaSquared.Fold
