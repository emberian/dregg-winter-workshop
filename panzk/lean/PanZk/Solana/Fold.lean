import PanZk.Solana.Blake3
import PanZk.Solana.BankSlab

/-!
# Folding Solana banks into one receipt: the machine the fixed programs run

A chain of banks is folded by the recursive cycle (`PanZk.Zkvm.CycleSound`), which registers one
Step program and one Join program and accepts a tree of their applications whose leaves are a
constant start state. Both programs are fixed: nothing in them depends on a bank's number of
changes or on its account sizes. The varying lengths are data of the machine below.

**State (`St`).** One record of registers, decoded from the state words by `dec`:

* a chain of banks (`banks = true`): the bank hash `h0` the chain starts from, the bank hash `h`
  it reaches, and the number of banks `k`;
* otherwise a run of account changes: how many were closed (`n`), the first and last address,
  and the sum `acc` of their lattice contributions in `(Z/2^16)^1024`; the change in progress
  (its address, which sides it has and which are finished, the root node of its old image); and
  the image in progress: chunks and bytes absorbed, a stack of complete BLAKE3 subtrees, the root
  node once formed, the first 8 and the last 65 bytes.

**Step (`Acts`).** A Step application performs any sequence of the actions of `Act`: begin a
chain of banks at a given bank hash, open a change, absorb a chunk (pushing its chaining value,
or keeping it as the root of a one-chunk image), merge the two top subtrees (pushing the parent's
chaining value, or keeping the parent as the root), finish the old or the new image (its lattice
hash leaves or enters `acc`; its address, executable byte, lamports and length are checked), and
close the change. A merge is allowed exactly where BLAKE3's tree has a parent: the left subtree
holds a power of two of chunks and the right one at least one and at most as many.

**Join (`JAct`).** One of three actions on two states: concatenate two runs of changes whose
addresses increase across the seam; close a bank (left: a chain ending at `h`, right: the bank's
complete run of changes): open the parent's lattice vector from `h`, add `acc` and hash the
child bank (`BankSlab.bankHash`); or concatenate two chains of banks that meet at a bank hash.

The fixed circuits prove that every satisfying trace performs these actions on the decoded state
words. `Dreggference.Finality.SolanaFold` proves that a tree of them from the empty state ending
in a chain of `k` banks is a `SolanaChain.Chain` of `k` steps from an opening of `h0` to `h`,
or exhibits a SHA-256 collision.
-/

namespace PanZk.Solana.Fold

open PanZk.Solana.Blake3
open PanZk.Solana.BankSlab (Raw serialize bankHash)
open PanZk.Passkey (sha256)

set_option autoImplicit false

abbrev Bytes := List UInt8
abbrev Word := BitVec 64

/-! ## Registers -/

/-- A complete subtree on the stack: its chaining value and its number of chunks. -/
structure Entry where
  cv : W8
  count : Nat

/-- The machine's registers. The fields of a chain of banks and of a run of changes are both
present; `banks` says which the state is. -/
structure St where
  banks : Bool
  h0 : Bytes
  h : Bytes
  k : Nat
  n : Nat
  first : Bytes
  last : Bytes
  acc : Raw
  active : Bool
  key : Bytes
  hasOld : Bool
  hasNew : Bool
  oldDone : Bool
  newDone : Bool
  oldRoot : Output
  chunks : Nat
  len : Nat
  ended : Bool
  stack : List Entry
  root : Option Output
  head : Bytes
  tail : Bytes

def zeros (n : Nat) : Bytes := List.replicate n 0

/-- The last `k` elements. -/
def lastN {α : Type} (k : Nat) (l : List α) : List α := l.drop (l.length - k)

/-- Little-endian value of a byte string. -/
def leNat (bs : Bytes) : Nat := bs.foldr (fun b acc => b.toNat + 256 * acc) 0

/-- The largest image: 73 bytes around 10 MiB of data (`PanZk.Solana.maxData`). -/
def maxImage : Nat := 73 + PanZk.Solana.maxData

/-- Coordinatewise sum in `Z/2^16`. -/
def plus (a b : Raw) : Raw := fun i => a i + b i

def zeroRaw : Raw := fun _ => 0

/-- Coordinate `i` of the lattice hash of the image whose root node is `o`: the `i`-th
little-endian `u16` of its 2048-byte extended output (`Blake3.lattice` of that image). -/
def latticeOut (o : Output) (i : Fin 1024) : Fin 65536 :=
  let x := (o.root (i.val / 32))[(i.val % 32) / 2]
  ⟨(x.toNat >>> (16 * (i.val % 2))) % 65536, Nat.mod_lt _ (by decide)⟩

theorem lattice_eq (img : Bytes) (i : Fin 1024) : lattice img i = latticeOut (rootOutput img) i := rfl

/-- The image registers at rest. -/
def St.resetImage (s : St) : St :=
  { s with chunks := 0, len := 0, ended := false, stack := [], root := none, head := zeros 8,
           tail := zeros 65 }

/-- The registers after absorbing the chunk `c`, before its node is pushed or kept. -/
def St.absorb (s : St) (c : Bytes) : St :=
  { s with chunks := s.chunks + 1, len := s.len + c.length, ended := decide (c.length < 1024),
           head := if s.chunks = 0 then (c ++ zeros 8).take 8 else s.head,
           tail := lastN 65 (s.tail ++ c) }

/-- The checks on a finished image whose root node is `o`: a single complete tree, 73 bytes to
`maxImage`, positive lamports, an executable byte `0` or `1`, and the change's address as its
last 32 bytes. -/
structure Finishable (s : St) (o : Output) : Prop where
  work : s.banks = false
  active : s.active = true
  root : s.root = some o
  stack : s.stack = []
  min : 73 ≤ s.len
  max : s.len ≤ maxImage
  lamports : 0 < leNat s.head
  flag : s.tail.head? = some 0 ∨ s.tail.head? = some 1
  key : s.tail.drop 33 = s.key

/-- The actions a Step application may perform, in any number and order. -/
inductive Act : St → St → Prop
  /-- Start a chain of banks at the bank hash `h`. -/
  | begin (s t : St) (h : Bytes) : h.length = 32 → t.banks = true → t.h0 = h → t.h = h →
      t.k = 0 → Act s t
  /-- Open the change at address `key`, with an old image when `o`, a new one when `nw`. -/
  | openChange (s : St) (key : Bytes) (o nw : Bool) : s.banks = false → s.active = false →
      key.length = 32 → (o || nw) = true → (s.n = 0 ∨ s.last < key) →
      Act s (St.resetImage { s with active := true, key := key, hasOld := o, hasNew := nw,
                                    oldDone := false, newDone := false })
  /-- Absorb a chunk and push its chaining value. -/
  | chunkPush (s : St) (c : Bytes) : s.banks = false → s.active = true → s.root = none →
      s.ended = false → 0 < c.length → c.length ≤ 1024 →
      Act s { s.absorb c with stack := s.stack ++ [⟨(chunkOutput c s.chunks).chain, 1⟩] }
  /-- Absorb the only chunk of an image and keep its node as the root. -/
  | chunkRoot (s : St) (c : Bytes) : s.banks = false → s.active = true → s.root = none →
      s.chunks = 0 → 0 < c.length → c.length ≤ 1024 →
      Act s { s.absorb c with root := some (chunkOutput c 0) }
  /-- Replace the two top subtrees by their parent's chaining value. -/
  | mergePush (s : St) (pre : List Entry) (l r : Entry) : s.banks = false → s.active = true →
      s.root = none → s.stack = pre ++ [l, r] → (∃ j, l.count = 2 ^ j) → 1 ≤ r.count →
      r.count ≤ l.count →
      Act s { s with stack := pre ++ [⟨(parentOutput l.cv r.cv).chain, l.count + r.count⟩] }
  /-- Replace the only two subtrees by their parent, kept as the root. -/
  | mergeRoot (s : St) (l r : Entry) : s.banks = false → s.active = true → s.root = none →
      s.stack = [l, r] → (∃ j, l.count = 2 ^ j) → 1 ≤ r.count → r.count ≤ l.count →
      Act s { s with stack := [], root := some (parentOutput l.cv r.cv) }
  /-- Finish the old image: its lattice hash leaves `acc`. -/
  | finishOld (s : St) (o : Output) : Finishable s o → s.hasOld = true → s.oldDone = false →
      Act s (St.resetImage { s with acc := fun i => s.acc i - latticeOut o i, oldRoot := o,
                                    oldDone := true })
  /-- Finish the new image: its lattice hash enters `acc`. Its root node differs from the old
  image's, so the two images differ. -/
  | finishNew (s : St) (o : Output) : Finishable s o → s.hasNew = true → s.newDone = false →
      (s.hasOld = true → s.oldDone = true ∧ o ≠ s.oldRoot) →
      Act s (St.resetImage { s with acc := fun i => s.acc i + latticeOut o i, newDone := true })
  /-- Close the change. -/
  | close (s : St) : s.banks = false → s.active = true → (s.hasOld = true → s.oldDone = true) →
      (s.hasNew = true → s.newDone = true) →
      Act s { s with active := false, n := s.n + 1,
                     first := if s.n = 0 then s.key else s.first, last := s.key }

/-- What one Step application does: a sequence of actions. -/
inductive Acts : St → St → Prop
  | refl (s : St) : Acts s s
  | cons {s m t : St} : Act s m → Acts m t → Acts s t

/-- What one Join application does. -/
inductive JAct : St → St → St → Prop
  /-- Two runs of changes whose addresses increase across the seam. -/
  | concat (a b c : St) : a.banks = false → b.banks = false → a.active = false →
      b.active = false → (a.n = 0 ∨ b.n = 0 ∨ a.last < b.first) → c.banks = false →
      c.active = false → c.n = a.n + b.n → c.first = (if a.n = 0 then b.first else a.first) →
      c.last = (if b.n = 0 then a.last else b.last) → c.acc = plus a.acc b.acc → JAct a b c
  /-- Close a bank: the chain `a` ends at the parent `a.h`; `b` is the bank's whole run of
  changes. `raw` with some 32-byte `inner` hashes to `a.h` (the parent's lattice vector, opened);
  the child's vector is `raw + b.acc`, its hash Agave's bank hash. -/
  | close (a b c : St) (sig : UInt64) (last inner : Bytes) (raw : Raw) : a.banks = true →
      b.banks = false → b.active = false → b.n ≤ 65536 → last.length = 32 →
      inner.length = 32 → sha256 (inner ++ serialize raw) = a.h → c.banks = true →
      c.h0 = a.h0 → c.h = bankHash a.h sig last (plus raw b.acc) → c.k = a.k + 1 → JAct a b c
  /-- Two chains of banks that meet. -/
  | chain (a b c : St) : a.banks = true → b.banks = true → a.h = b.h0 → c.banks = true →
      c.h0 = a.h0 → c.h = b.h → c.k = a.k + b.k → JAct a b c

/-! ## State words -/

/-- The low 32 bits of a word. -/
def lo32 (x : Word) : UInt32 := UInt32.ofNat x.toNat

/-- Bytes `4 i .. 4 i + 3` of a little-endian register in the low halves of its words. -/
def leBytes32 (x : UInt32) : Bytes := wordBytes x

/-- Bytes of a big-endian register (a SHA-256 digest): each low half most significant first. -/
def beBytes32 (x : UInt32) : Bytes := (wordBytes x).reverse

/-- Word positions of the registers. Bytes registers hold four bytes per word in the low 32
bits; `h0` and `h` big-endian per word (as SHA-256 outputs them), the others little-endian (as
BLAKE3 reads its message). Counts and flags are whole words; a flag is bit 0. An `Output` is
its chaining value (8 words), block (16), counter, length and flags. `acc` is last: coordinate
`i` is the low 16 bits of word `accAt + i`. -/
def tagAt : Nat := 0
def h0At : Nat := 1
def hAt : Nat := 9
def kAt : Nat := 17
def nAt : Nat := 18
def firstAt : Nat := 19
def lastAt : Nat := 27
def activeAt : Nat := 35
def keyAt : Nat := 36
def hasOldAt : Nat := 44
def hasNewAt : Nat := 45
def oldDoneAt : Nat := 46
def newDoneAt : Nat := 47
def oldRootAt : Nat := 48
def chunksAt : Nat := 75
def lenAt : Nat := 76
def endedAt : Nat := 77
def depthAt : Nat := 78
/-- The stack's capacity: a tree of `n` chunks built in order needs at most `log2 n + 1`
subtrees at once, 15 for the 10,241 chunks of the largest image. -/
def depthMax : Nat := 16
def stackAt : Nat := 79
def rootSetAt : Nat := stackAt + 9 * depthMax
def rootAt : Nat := rootSetAt + 1
def headAt : Nat := rootAt + 27
def tailAt : Nat := headAt + 2
def accAt : Nat := tailAt + 17
/-- Number of state words. -/
def stateWords : Nat := accAt + 1024

theorem stateWords_eq : stateWords = 1294 := rfl

section Decode
variable (w : List Word)

def wd (i : Nat) : Word := w.getD i 0
def flagAt (i : Nat) : Bool := (wd w i).getLsbD 0
def natAt (i : Nat) : Nat := (wd w i).toNat
def u32At (i : Nat) : UInt32 := lo32 (wd w i)
def leAt (i words : Nat) : Bytes := (List.range words).flatMap fun j => leBytes32 (u32At w (i + j))
def beAt (i words : Nat) : Bytes := (List.range words).flatMap fun j => beBytes32 (u32At w (i + j))
def w8At (i : Nat) : W8 := Vector.ofFn fun j => u32At w (i + j.val)
def w16At (i : Nat) : W16 := Vector.ofFn fun j => u32At w (i + j.val)

def outputAt (i : Nat) : Output :=
  ⟨w8At w i, w16At w (i + 8), natAt w (i + 24), u32At w (i + 25), u32At w (i + 26)⟩

def entryAt (j : Nat) : Entry := ⟨w8At w (stackAt + 9 * j), natAt w (stackAt + 9 * j + 8)⟩

/-- The registers the state words hold. -/
def dec : St where
  banks := flagAt w tagAt
  h0 := beAt w h0At 8
  h := beAt w hAt 8
  k := natAt w kAt
  n := natAt w nAt
  first := leAt w firstAt 8
  last := leAt w lastAt 8
  acc := fun i => ⟨natAt w (accAt + i.val) % 65536, Nat.mod_lt _ (by decide)⟩
  active := flagAt w activeAt
  key := leAt w keyAt 8
  hasOld := flagAt w hasOldAt
  hasNew := flagAt w hasNewAt
  oldDone := flagAt w oldDoneAt
  newDone := flagAt w newDoneAt
  oldRoot := outputAt w oldRootAt
  chunks := natAt w chunksAt
  len := natAt w lenAt
  ended := flagAt w endedAt
  stack := (List.range (min (natAt w depthAt) depthMax)).map (entryAt w)
  root := if flagAt w rootSetAt then some (outputAt w rootAt) else none
  head := leAt w headAt 2
  tail := (leAt w tailAt 17).take 65

end Decode

theorem dec_h0_length (w : List Word) : (dec w).h0.length = 32 := by
  simp [dec, beAt, beBytes32, wordBytes]; rfl

theorem dec_h_length (w : List Word) : (dec w).h.length = 32 := by
  simp [dec, beAt, beBytes32, wordBytes]; rfl

end PanZk.Solana.Fold
