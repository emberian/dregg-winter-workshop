-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentEmit
import PanZk.Zkvm.SemVmBookDigest
import PanZk.Zkvm.FpPcsLink
import PanZk.Zkvm.SolanaSquaredBook.Program

/-!
# Consecutive batches of a SolanaSquared ledger as one proof

A state book whose run verifies `k` transparent proofs of the step book, each from the root the one before it left, and ends
in one statement: from the first's root to the last's, of one instance. The verifier of a proof of it holds no child proof.

**The statement is a span's** (`SolanaSquaredBook/BatchSpan`): the actions of all the children, and the digests of the
claims they leave, of the entries they took in and of the exits they paid, each one chain over the children's in order. A
child's own digests are chains from zero, and a chain cannot be continued from its end without its blocks, so the run holds
the blocks: for each child and each of the three digests it hashes them from zero, which must give the child's digest, and
into the chain so far (`chainProg`, one lane a block). So a child that leaves claims is carried, not refused; whoever
checks the fold is told the claims as whoever checks a batch is, and L1 settles a fold as it settles a span.

**The children's verifier** is the transparent child book (`TransparentEmit.book`: every coprocessor run, the replay of the
duplex, the binding step and the `BinPcs` opening), built for the *shape* of a batch and for any statement. The words of
the statement that differ between two batches (`varying`) are absorbed unchecked where they occur: in the header, and among
the constants of the wiring run, whose program recovers their bits (`TransparentWiring.freeBits`). The copies
of the book are relocated (`FpPcsLink.relocate`), each reading its own part of the heap.

**The fold** (`foldProg`, region 0) calls the copies in order and reads the statements from the words they absorbed. For
each child the wiring's words are the header's, the instance is the public one, and it starts where the one before it ends.

A child's other header words (the program's digest, the entry, the fuel limit, the outcome, the trace's shape, the
layout and the opening's parameters) are constants of the book. The shape is that of a *room* (`panzk-zkvm`
`solana_squared::step::l1::Room`): every batch with no more items of each kind than the room has is proved at it, so a
fold is of any `k` such batches.
-/

namespace PanZk.Zkvm.SolanaSquared.Fold

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book (DW readD allocD sameD hashD dwAt)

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

/-- For each varying word, the wiring's copy is the header's. -/
def wiredM (header : Nat) (p : W .u64) : List (Nat × Nat) → SemM Unit
  | [] => pure ()
  | (i, w) :: rest => do
    let a ← wordM p (header + i)
    let b ← wordM p w
    requireEqW a b
    wiredM header p rest

/-- A child's statement as wires: the roots before and after, the instance, and the step book's outputs: the actions, and the
digests of the claims, of the entries and of the exits. -/
structure Stated where
  pre : DW
  post : DW
  inst : DW
  acts : W .u64
  claims : DW
  deposits : DW
  exits : DW

/-- A child's statement, its wiring's words the header's. -/
def statementM (at_ : Places) (p : W .u64) : SemM Stated := do
  wiredM at_.header p at_.wiring
  let pre ← fourM (fun i => wordM p (at_.header + i)) preAt
  let post ← fourM (fun i => wordM p (at_.header + i)) settledAt
  let inst ← fourM (fun i => wordM p (at_.header + i)) instAt
  let acts ← wordM p (at_.header + outsAt)
  let cl ← fourM (fun i => wordM p (at_.header + i)) (outsAt + 1)
  let dp ← fourM (fun i => wordM p (at_.header + i)) (outsAt + 5)
  let ex ← fourM (fun i => wordM p (at_.header + i)) (outsAt + 9)
  pure ⟨pre, post, inst, acts, cl, dp, ex⟩

/-- The cells a child has at the start of the heap, child `i` from cell `kidCells * i`: its base and descriptor, then of its
claims, of the entries it took in and of its exits the first cell of their blocks and how many there are. -/
def kidCells : Nat := 4

/-- Actions a child has fewer than, so that the sum over the children is the number it is. -/
def actsBound : Nat := 2 ^ 48

/-- Region `self`: one lane a block. The blocks are hash records one after another from the cell `arg0`, and `arg1` of them
are left. Carried are two digests, and each block is hashed into both. The last lane returns a cell of pointers to the two. -/
def chainProg (self : Nat) : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let a : DW := dwAt 2
  let g : DW := dwAt 6
  let one ← constW 1#64
  let k ← constW (BitVec.ofNat 64 self)
  let more ← neZeroW n
  let r ← withGuard more (do
    let b ← readD p
    let a' ← hashD a b
    let g' ← hashD g b
    let p' ← addKW p 2#64
    let n' ← n -w one
    callNextW k p' n' (a'.wires ++ g'.wires))
  let last ← ~w more
  let e ← withGuard last (do
    let x ← allocD a
    let y ← allocD g
    consAllocW x.fromHashPtr y.fromHashPtr)
  muxW more r (⟨e.id⟩ : W .u64)

/-- The blocks named by cell `cell` hash from zero to the child's digest `d`; the chain `cur` with the same blocks hashed
in. -/
def itemsM (chain cell : Nat) (z d cur : DW) : SemM DW := do
  let c ← constW (BitVec.ofNat 64 cell)
  let l ← consReadW c.toConsPtr
  let k ← constW (BitVec.ofNat 64 chain)
  let r ← callW k l.1 l.2 (z.wires ++ cur.wires)
  let e ← consReadW r.toConsPtr
  let x ← readD e.1
  let y ← readD e.2
  sameD x d
  pure y

/-- What a fold has of the children so far: the root the last one left, their actions, and the chains of their claims, of the
entries they took in and of their exits. -/
structure Sofar where
  root : DW
  acts : W .u64
  claims : DW
  deposits : DW
  exits : DW

/-- Child `i`, whose verifier is at `region`, after the children `s` is of: it starts where they end and is of the instance, and
`s` with what it adds. `z` is the digest of nothing and `bound` is `actsBound`. -/
def kidM (at_ : Places) (chain : Nat) (inst z : DW) (bound : W .u64) (region i : Nat) (s : Sofar) : SemM Sofar := do
  let c ← constW (BitVec.ofNat 64 (kidCells * i))
  let bd ← consReadW c.toConsPtr
  let p ← childM region bd.1 bd.2
  let st ← statementM at_ p
  sameD st.pre s.root
  sameD st.inst inst
  requireLtW st.acts bound
  let acts ← s.acts +w st.acts
  let cl ← itemsM chain (kidCells * i + 1) z st.claims s.claims
  let dp ← itemsM chain (kidCells * i + 2) z st.deposits s.deposits
  let ex ← itemsM chain (kidCells * i + 3) z st.exits s.exits
  pure ⟨st.post, acts, cl, dp, ex⟩

/-- The children in order, each with its verifier's first region and its number. -/
def kidsM (at_ : Places) (chain : Nat) (inst z : DW) (bound : W .u64) : List (Nat × Nat) → Sofar → SemM Sofar
  | [], s => pure s
  | (region, i) :: rest, s => do
    let s' ← kidM at_ chain inst z bound region i s
    kidsM at_ chain inst z bound rest s'

/-- `0`: carried are the root before and the instance. `kids` are the first regions of the children's verifiers, in the
children's order, and `chain` is the region of `chainProg`. The outputs are a state book's: a cell each, the last first. -/
def foldProg (at_ : Places) (kids : List Nat) (chain : Nat) : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let inst : DW := dwAt 6
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let bound ← constW (BitVec.ofNat 64 actsBound)
  let s ← kidsM at_ chain inst z bound kids.zipIdx ⟨pre, zero, z, z, z⟩
  let post ← allocD s.root
  let s12 ← consAllocW s.exits.d zero
  let s11 ← consAllocW s.exits.c s12.fromConsPtr
  let s10 ← consAllocW s.exits.b s11.fromConsPtr
  let s9 ← consAllocW s.exits.a s10.fromConsPtr
  let s8 ← consAllocW s.deposits.d s9.fromConsPtr
  let s7 ← consAllocW s.deposits.c s8.fromConsPtr
  let s6 ← consAllocW s.deposits.b s7.fromConsPtr
  let s5 ← consAllocW s.deposits.a s6.fromConsPtr
  let s4 ← consAllocW s.claims.d s5.fromConsPtr
  let s3 ← consAllocW s.claims.c s4.fromConsPtr
  let s2 ← consAllocW s.claims.b s3.fromConsPtr
  let s1 ← consAllocW s.claims.a s2.fromConsPtr
  let s0 ← consAllocW s.acts s1.fromConsPtr
  let ret ← consAllocW post.fromHashPtr s0.fromConsPtr
  pure ret.fromConsPtr

/-- The public words are the step book's: the instance; the actions, then the digests of the claims, of the entries and of
the exits. -/
def foldAbi : StateAbi := ⟨4, 13⟩

/-- The fold of `k` children over the children's verifier `child`. -/
def foldBook (k : Nat) (at_ : Places) (child : SemBook) : SemBook :=
  let n := child.srcs.length
  let chain := 1 + k * n
  { name := "solana_squared_fold_v2", hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := SemM.regionC 0 "ssq_fold" 1 8 (foldProg at_ ((List.range k).map fun i => 1 + i * n) chain) ::
      ((List.range k).flatMap fun i => FpPcsLink.relocate (1 + i * n) child) ++
      [SemM.regionC chain "ssq_fold_chain" 1 8 (chainProg chain)] }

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

/-- `ssq-fold-emit <dir> <k>`: from the shape of a batch's transparent proof in `dir`, the state book of the fold of `k` such
batches, the digest that names it in a statement (`digest.txt`) and the plans of a child's opening. -/
def emit (dir : String) (k : Nat) : IO Unit := do
  unless 0 < k && k * actsBound < 2 ^ 64 do throw (IO.userError s!"a fold of {k} children")
  let { verifier := P, places := at_, bitsAt, words } ← shape Dsig.BinField.bin320 dir
  unless words == stWords do throw (IO.userError s!"a statement of {words} words is not the step book's")
  let B ← P.withOpening
  let (child, _) ← B.checked
  let book := foldBook k at_ child
  let regs := book.regions
  unless regs.all fun r => decide (SemVmLinks.RegionWF book r) do
    throw (IO.userError "the widths of the fold's ports do not agree")
  let bytes := encodeStateBook book foldAbi
  IO.FS.writeBinFile s!"{dir}/solana_squared_fold.semstate" bytes
  let digest := Dsig.Emit.turboShake256List bytes.data.toList SemVmBookDigest.bookDomain SemVmBookDigest.digestBytes
  IO.FS.writeFile s!"{dir}/digest.txt" (String.join (digest.map SemVmBookDigest.hexByte) ++ "\n")
  B.writePlans dir
  IO.println s!"fold of {k}: {book.srcs.length} regions, {bytes.size} bytes, {at_.wiring.length} statement words of each child, bits from exports word {bitsAt}"

#assert_std_axioms chainProg itemsM kidM kidsM foldProg foldBook shape emit

end PanZk.Zkvm.SolanaSquared.Fold
