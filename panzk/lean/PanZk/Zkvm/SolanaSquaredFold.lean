-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.TransparentEmit
import PanZk.Zkvm.SemVmBookDigest
import PanZk.Zkvm.TransparentMachineBook
import PanZk.Zkvm.SolanaSquaredBook.Program

/-!
# Consecutive batches of a SolanaSquared ledger as one proof, at any depth

A state book whose run verifies `k` transparent proofs, each of a batch of the step book or of such a fold, each from the root
the one before it left, and ends in one statement: from the first's root to the last's, of one instance. The verifier of a proof
of it holds no child proof.

**The statement is a span's** (`SolanaSquaredBook/BatchSpan`): the actions of all the children, and the digests of the
claims they leave, of the entries they took in and of the exits they paid, each one chain over the children's in order. A
child's own digests are chains from zero, and a chain cannot be continued from its end without its blocks, so the run holds
the blocks: for each child and each of the three digests it hashes them from zero, which must give the child's digest, and
into the chain so far (`chainProg`, one lane a block). So a child that leaves claims is carried, not refused; whoever
checks the fold is told the claims as whoever checks a batch is, and L1 settles a fold as it settles a span.

**The children's verifier** is the one of every shape (`TransparentMachine.machineBook`), once for all children: a child's part of
the heap starts with the descriptor of its shape, whose name the verifier leaves before the child's statement (its *out record*).

**The keys** are the names of the descriptors that a tree of proofs is made of, one list whose hash is a public word of each proof in it that takes in others. The first name is of
proofs of this book and the second of closings (`SolanaSquaredClosing`), and a child under either must have the same keys in its statement; the third is of proofs of orders, which are of no
batch and no child here; the others are of the step book's proofs, in each room. So no book names a shape, itself or the other, and the keys of a proof are those of everything below it. Whoever checks
the root knows the list.
-/

namespace PanZk.Zkvm.SolanaSquared.Fold

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book (Dg DW readD allocD sameD hashD dwAt)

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

/-- Where the entry record holds statement word `i` of a book with `nargs` public arguments, from the record's first word (`sem_vm.rs`
`pin_entry_statement`): the first fifteen are where every book's entry has them, and in a state book's the arguments follow the
entry's own words, and each output is beside its list cell (`SemVmState.sArg`, `sOut`). -/
def entryWord (nargs i : Nat) : Nat :=
  if i < 4 then i + 1
  else if i < 8 then i - 4 + 8
  else if i = 8 then 5
  else if i = 9 then 6
  else if i = 10 then 7
  else if i < 15 then i - 11 + 16
  else if i < 15 + nargs then i - 15 + 24
  else 27 + nargs + 2 * (i - 15 - nargs)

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

/-- The words of an out record before the statement: the descriptor's name. -/
def nameWords : Nat := 4

/-- The public words of a fold after the instance: the hash of its keys. Its outputs come after them. -/
def keysAt : Nat := 19

/-- Verify the child whose part of the heap starts at `base`, and return where its out record is. The verifier's own checks are
on addresses below `2^32` from an even base. Word 9 of a descriptor is the cell of the out record, which the verifier returns. -/
def childM (base : W .u64) : SemM (W .u64) := do
  let zero ← constW 0#64
  let odd ← bit0W base
  let even ← ~w odd
  requireW even
  let top ← constW 0x100000000#64
  requireLtW base top
  let h ← addKW base 4#64
  let hd ← consReadW h.toConsPtr
  let out ← callW zero zero base []
  requireEqW out hd.2
  base +w out

/-- The number of the key that names the proofs of orders. A proof of it says nothing of a batch. -/
def ordersKey : Nat := 2

/-- And of the key that names the proofs of a transaction's rights (`SignedRights`), which say nothing of a batch either. -/
def rightsKey : Nat := 3

/-- The child with the out record at `p` is of the shape that key `j` names, of the `n` keys whose blocks start at `first`, and that is neither the orders' nor the rights'; and if
it is one of the first two, a fold's or a closing's, its keys are `keys`. The result is `p`, or for such a child `p` with the cells of the keys added, so that the
outputs are at one place from it. -/
def keyM (p j first n : W .u64) (keys : DW) : SemM (W .u64) := do
  requireLtW j n
  -- The two rooms end at slot five. Execution descriptors (slots 6 and 7) never state a span.
  let past ← constW 6#64
  requireLtW j past
  let t ← j +w j
  let c ← first +w t
  let want ← readD c
  let name ← fourM (fun i => wordM p (0 + i)) 0
  sameD name want
  let two ← constW (BitVec.ofNat 64 ordersKey)
  -- The numbers `2` and `3`: the orders' and the rights'.
  let half ← shrW j 1
  let one ← constW 1#64
  let o ← eqW half one
  let batch ← ~w o
  requireW batch
  let f ← ltW j two
  let own ← fourM (fun i => wordM p (nameWords + i)) keysAt
  let a ← muxW f own.a keys.a
  let b ← muxW f own.b keys.b
  let c ← muxW f own.c keys.c
  let d ← muxW f own.d keys.d
  sameD ⟨a, b, c, d⟩ keys
  let zero ← constW 0#64
  let s ← muxW f two zero
  p +w s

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

/-- A child's statement: the roots and the instance from its out record at `p`, the outputs from `q`. -/
def statementM (p q : W .u64) : SemM Stated := do
  let pre ← fourM (fun i => wordM p (nameWords + i)) preAt
  let post ← fourM (fun i => wordM p (nameWords + i)) settledAt
  let inst ← fourM (fun i => wordM p (nameWords + i)) instAt
  let acts ← wordM q (nameWords + outsAt)
  let cl ← fourM (fun i => wordM q (nameWords + i)) (outsAt + 1)
  let dp ← fourM (fun i => wordM q (nameWords + i)) (outsAt + 5)
  let ex ← fourM (fun i => wordM q (nameWords + i)) (outsAt + 9)
  pure ⟨pre, post, inst, acts, cl, dp, ex⟩

/-- The cells a child has at the start of the heap, child `i` from cell `kidCells * i`: its base and which key it is of, then of its
claims, of the entries it took in and of its exits the first cell of their blocks and how many there are. After the children the
same of the keys. -/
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

/-- What every child is checked against: the instance, the digest of nothing, `actsBound`, and the keys: their hash, the first
cell of their blocks and how many there are. -/
structure Common where
  inst : DW
  z : DW
  bound : W .u64
  keys : DW
  first : W .u64
  count : W .u64

/-- Child `i` after the children `s` is of: it is of one of the keys, starts where they end and is of the instance, and `s` with
what it adds. -/
def kidM (chain : Nat) (k : Common) (i : Nat) (s : Sofar) : SemM Sofar := do
  let c ← constW (BitVec.ofNat 64 (kidCells * i))
  let bd ← consReadW c.toConsPtr
  let p ← childM bd.1
  let q ← keyM p bd.2 k.first k.count k.keys
  let st ← statementM p q
  sameD st.pre s.root
  sameD st.inst k.inst
  requireLtW st.acts k.bound
  let acts ← s.acts +w st.acts
  let cl ← itemsM chain (kidCells * i + 1) k.z st.claims s.claims
  let dp ← itemsM chain (kidCells * i + 2) k.z st.deposits s.deposits
  let ex ← itemsM chain (kidCells * i + 3) k.z st.exits s.exits
  pure ⟨st.post, acts, cl, dp, ex⟩

/-- The children in order, each by its number. -/
def kidsM (chain : Nat) (k : Common) : List Nat → Sofar → SemM Sofar
  | [], s => pure s
  | i :: rest, s => do
    let s' ← kidM chain k i s
    kidsM chain k rest s'

/-- The words that a fold carries: the root before, the instance and, if it is not `fixed`, the hash of the keys. A closing's are never fixed. -/
def carried (fixed : Option Dg) : Nat := if fixed.isSome then 8 else 12

/-- The hash of the keys: a constant, or carried. -/
def keysM : Option Dg → SemM DW
  | none => pure (dwAt 10)
  | some d => do
    let a ← constW d.a
    let b ← constW d.b
    let c ← constW d.c
    let d ← constW d.d
    pure ⟨a, b, c, d⟩

/-- The entry of a fold of `n` children: carried are the root before, the instance and the hash of the keys unless it is `fixed`.
`chain` is the region of `chainProg`. The outputs are a state book's: a cell each, the last first. -/
def foldProg (fixed : Option Dg) (n chain : Nat) : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let inst : DW := dwAt 6
  let keys ← keysM fixed
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let bound ← constW (BitVec.ofNat 64 actsBound)
  let _ ← itemsM chain (kidCells * n) z keys z
  let kc ← constW (BitVec.ofNat 64 (kidCells * n))
  let kl ← consReadW kc.toConsPtr
  let s ← kidsM chain ⟨inst, z, bound, keys, kl.1, kl.2⟩ (List.range n) ⟨pre, zero, z, z, z⟩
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

/-- The public words: the instance and, unless it is fixed, the hash of the keys; the actions, then the digests of the claims, of the entries and of
the exits, as the step book has them. -/
def foldAbi (fixed : Option Dg) : StateAbi := ⟨carried fixed - 4, 13⟩

/-- The fold's own regions come after the verifier's nine: its entry, where a run starts, and the chain. -/
def entryId : Nat := 9
def chainId : Nat := 10

/-- The fold of `n` children. With no `fixed` keys their hash is in its statement, so that it can be a child of itself. A *root* is of one child and has them
fixed, once the emitter knows the shapes: its statement is a batch's, word for word, and it is no child of anything. L1 checks that one, over whatever tree of proofs there is. -/
def foldBook (fixed : Option Dg) (n : Nat) : SemBook :=
  { name := if fixed.isSome then "solana_squared_root" else "solana_squared_fold", hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := TransparentMachine.machineBook.srcs ++
      [SemM.regionC entryId "ssq_fold" 1 (carried fixed) (foldProg fixed n chainId), SemM.regionC chainId "ssq_fold_chain" 1 8 (chainProg chainId)] }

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
  let some [words, nargs] := shapeLine shape ["statement_words"] | bad "shape.txt: expected statement_words <count> <arguments>"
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
    match W.fixedWords.findIdx? (·.1 == entry / 64 + entryWord nargs i) with
    | some k => free := free ++ [(i, k)]
    | none => bad s!"the wiring does not pin statement word {i}"
  unless W.fixedWords.all (fun (w, _) => (W.fixedWords.filter (·.1 == w)).length == 1) do bad "a word pinned twice"
  let B ← buildSteps F dir (fun i => (varying words).any fun j => header + j == i)
    fun fam ps => if fam == "wiring" then ps ++ close.epos :: free.map (·.2) else ps
  -- The run absorbs its index and the header's length before the header's words.
  let at_ : Places := ⟨header, free.map fun (i, k) => (i, run.cur.apos + 2 + W.valuePlace k)⟩
  return { verifier := B, places := at_, bitsAt := close.epos, words }

/-- Write the state book `book` to `<dir>/<name>.semstate`, and the digest that names it in a statement to `<dir>/<name>.digest`. -/
def writeBook (dir name : String) (book : SemBook) (abi : StateAbi) : IO Unit := do
  let regs := book.regions
  unless regs.all fun r => decide (SemVmLinks.RegionWF book r) do
    throw (IO.userError s!"{name}: the widths of its ports do not agree")
  let bytes := encodeStateBook book abi
  IO.FS.writeBinFile s!"{dir}/{name}.semstate" bytes
  let digest := Dsig.Emit.turboShake256List bytes.data.toList SemVmBookDigest.bookDomain SemVmBookDigest.digestBytes
  IO.FS.writeFile s!"{dir}/{name}.digest" (String.join (digest.map SemVmBookDigest.hexByte) ++ "\n")
  IO.println s!"{name}: {book.srcs.length} regions, {bytes.size} bytes"

/-- `ssq-fold-emit <dir> <n>`: the state book of a fold of `n` children, `solana_squared_fold`. `ssq-fold-emit <dir> <four words>`: `solana_squared_root`, over one child, whose keys hash to the
words. -/
def main (args : List String) : IO Unit := do
  let bad {α : Type} : IO α := throw (IO.userError "usage: ssq-fold-emit <dir> (<children> | <four words of the keys' hash>)")
  let dir :: words := args | bad
  match words.mapM String.toNat? with
  | some [n] =>
    unless 0 < n && n * actsBound < 2 ^ 64 do throw (IO.userError s!"a fold of {n} children")
    writeBook dir "solana_squared_fold" (foldBook none n) (foldAbi none)
  | some [a, b, c, d] =>
    let k := some ⟨BitVec.ofNat 64 a, BitVec.ofNat 64 b, BitVec.ofNat 64 c, BitVec.ofNat 64 d⟩
    writeBook dir "solana_squared_root" (foldBook k 1) (foldAbi k)
  | _ => bad

#assert_std_axioms chainProg itemsM kidM kidsM foldProg foldBook shape main

end PanZk.Zkvm.SolanaSquared.Fold
