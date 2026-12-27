-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredBook.ClosedRules
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgramWords
import PanZk.Zkvm.SolanaSquaredBook.StepRightsBook
import PanZk.Zkvm.SolanaSquaredBook.Signature

/-!
# The claims of a transaction that moves bearer rights, as one proof

A right (`DRGRIGHT/v1`) is issued by an account, its home, and is one of the home's kinds. Who holds how much of it is a signed word in a cell, a plain account of the
step book (`StepRightsBook`): the home's is what it owes and at most zero, everybody else's is at least zero. A cell moves by a leg without a flow, and nobody signs for a
cell. What makes such a leg good is the rest of its transaction, and no lane that reads one claim can say that.

**The transaction says what is done.** Its salt commits to a record (`saltBlocks`): each owner, with the digest of the changes of its cells. Every leg names the transaction, so whoever speaks for a leg speaks for
the record: by a one-time signature of the leg, or as a program whose proof says in which transaction it is (`boundKey` of `SolanaSquaredClosing`). A program that does not know of rights says nothing of a
record, and must not be made to; so the key of one that does ends its list of shapes with a mark (`rightsMark`), and no other program is an owner here.

**And what it says is done.** A program that pays for rights that come back has to know that they do. So such a transaction ends with one account of the ledger, the same for all (`rightsHome`), under a key that nobody
signs for and no program has (`rightsKeyOf`). Its leg moves nothing, and only this book shows it. The book makes the whole list of the transaction's accounts: the owners, each once, the cells of
the record, and this one. So a program that finds this account at the end of its transaction knows that what the record says of it is done, once.

The book here checks the claims of the owners who sign, then those of the cells, and that last one, in the batch's order. Its statement is of a stretch of a batch's claims, from the chain
before them to the chain after, for the instance; and the chain before ends with the legs of the owners that are programs, which others show. It checks

* that the transaction is of these accounts and of the salt of this record;
* of an owner's leg, that its key signed it, or that it is of a program that knows of rights;
* of a cell, that its place in the ledger is the one of its home, kind and owner; that it is within its bounds before and after; that its owner is one of the record, whose digest has
  the change; and that the changes of one right sum to zero, as integers.

* `rightsBook_semantics` (`SignedRightsSound`): an accepted run says so of its public words (`RightsSaid`).
* `runs_zero`: the changes of each right of each home sum to zero.
-/

namespace PanZk.Zkvm.SolanaSquared.Book

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemVmRefine
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemBookWP
open PanZk.Zkvm.SemVmState

set_option autoImplicit false

/-! ## The key of a right's cells -/

/-- What is absorbed for the first word: `DRGRIGHT/v1`, the 50 bytes of the home's address, the kind; and the sponge's padding. -/
def rightBlock₁ (home : Dg) (kind : Word) : List Word :=
  [0x5448474952475244#64] ++ spill 24 40 0x31762f0000000000#64 (home.words ++ [0#64]) ++ [0#64] ++ spill 40 24 0#64 [kind, 0x1f#64] ++
    List.replicate 7 0#64 ++ [0x8000000000000000#64]

/-- And for the others: `digest50("solana-squared.owing-port/v1", home, kind)`. -/
def rightBlock₂ (home : Dg) (kind : Word) : List Word :=
  [0x1c#64, 0x732d616e616c6f73#64, 0x6f2e646572617571#64, 0x726f702d676e6977#64, 0x0000003231762f74#64] ++ spill 32 32 0#64 (home.words ++ [0#64]) ++
    [0#64, 0x0008000000000000#64] ++ spill 48 16 0#64 [kind, 0x1f#64] ++ List.replicate 2 0#64 ++ [0x8000000000000000#64]

/-- The state after one block. -/
def oneBlock (P : Permutation) (l : List Word) : List Word := P (l ++ List.replicate 8 0#64)

/-- **The key of the cells of the right `kind` of `home`** (`dsig_solana_wire::frozen_rights::cell_vk`). Its first word is the right's asset. -/
def rightVk (P : Permutation) (home : Dg) (kind : Word) : Dg :=
  let x := headDg (oneBlock P (rightBlock₁ home kind))
  let y := headDg (oneBlock P (rightBlock₂ home kind))
  ⟨x.a ||| 0x8000000000000000#64, y.b, y.c, y.d⟩

/-! ## What the run reads -/

/-- The leg of an owner: its account, the commitments after and before, its key, what moves, the count, and whether it is signed here. For a program also what its key is of: the digest of
its shapes before the mark, and its terms. A signature may name a later slot than the leg's (`until`), which is then where a program's shapes are. -/
structure RightOwner where
  key : Dg
  com : Dg
  before : Dg
  vk : Dg
  d0 : Word
  a : Word
  d1 : Word
  nonce : Word
  how : Word
  shapes : Dg
  terms : Dg

/-- The slot that its signature names. -/
def RightOwner.until (o : RightOwner) : Word := o.shapes.a
/-- Whether the owner signs. -/
def RightOwner.signs (o : RightOwner) : Bool := o.how.getLsbD 0

/-- A cell that changes: the right's home and kind, the word before and after, the cell's count, and which of the owners has it. -/
structure Row where
  home : Dg
  kind : Word
  before : Word
  after : Word
  nonce : Word
  who : Word

/-- What all of a run is of, at the start of the heap: the transaction, `(where the cells are, how many)`, `(where the owners are, how many)`, `(the slot, the record's number)`, `(the count of
the last account, _)`, what is owed of the transaction's exits, the chain of claims before the programs' legs, and the digest of the record. -/
def rTxAt (mem : Heap) : Dg := recAt mem 0#64
def rRowsAt (mem : Heap) : Word × Word := mem 2#64
def rOwnersAt (mem : Heap) : Word × Word := mem 3#64
def rSlotAt (mem : Heap) : Word := (mem 4#64).1
def rNumberAt (mem : Heap) : Word := (mem 4#64).2
def rCountAt (mem : Heap) : Word := (mem 5#64).1
def rUpAt (mem : Heap) : Dg := recAt mem 6#64
def rPriorAt (mem : Heap) : Dg := recAt mem 8#64
def rSaltAt (mem : Heap) : Dg := recAt mem 10#64

/-- An owner has sixteen cells of the heap; those from the tenth on are for the signature, or for the program's key. -/
def ownAt (mem : Heap) (p : Word) : RightOwner :=
  ⟨recAt mem p, recAt mem (p + 2#64), recAt mem (p + 4#64), recAt mem (p + 6#64), (mem (p + 8#64)).1, (mem (p + 8#64)).2, (mem (p + 9#64)).1, (mem (p + 9#64)).2,
    (mem (p + 10#64)).1, recAt mem (p + 12#64), recAt mem (p + 14#64)⟩
def ownsAt (mem : Heap) : Word → Nat → List RightOwner
  | _, 0 => []
  | p, n + 1 => ownAt mem p :: ownsAt mem (p + 16#64) n

/-- A cell's record has six cells of the heap. -/
def rowAt (mem : Heap) (p : Word) : Row :=
  ⟨recAt mem p, (mem (p + 2#64)).1, (mem (p + 2#64)).2, (mem (p + 3#64)).1, (mem (p + 3#64)).2, (mem (p + 4#64)).1⟩
def rowsAt (mem : Heap) : Word → Nat → List Row
  | _, 0 => []
  | p, n + 1 => rowAt mem p :: rowsAt mem (p + 6#64) n

/-! ## What it says of them -/

def Row.units (r : Row) : Word := r.after - r.before

/-- **The changes of the owner with the number `i`**, in their order: whose right, which kind, and how many units, a signed word. -/
def rightsOf (i : Word) (rs : List Row) : List Dg := rs.flatMap fun r => if r.who = i then [r.home, ⟨r.kind, r.units, 0#64, 0#64⟩] else []

def RightOwner.leg (o : RightOwner) (tx inst : Dg) (slot : Word) : List Dg := legOf tx o.key o.com o.d0 o.a o.d1 o.before o.vk inst o.nonce slot

/-- The last of the shapes of a program that knows of rights. It is no descriptor's name. -/
def rightsMark : Dg := ⟨27#64, 0#64, 0#64, 0#64⟩

/-- The blocks after the first of the key of a program that knows of rights. -/
def markedBlocks (H : Comp) (shapes terms : Dg) : List Dg := [H shapes rightsMark, terms] ++ List.replicate keyDepth ⟨19#64, 0#64, 0#64, 0#64⟩
/-- **The key of a program that knows of rights**: a `boundKey` whose list of shapes ends with the mark. -/
def markedKey (H : Comp) (shapes terms : Dg) (a : Word) : Dg := chainFrom H ⟨23#64, a, 0#64, 0#64⟩ (markedBlocks H shapes terms)

/-- The leg of the number `i` owner is signed, or is of a program that knows of rights. -/
structure RightOwner.Good (H : Comp) (Q : Asked) (tx inst : Dg) (slot : Word) (rs : List Row) (i : Word) (o : RightOwner) : Prop where
  leg : ChainIn H Q Dg.zero (o.leg tx inst slot)
  rights : ChainIn H Q Dg.zero (rightsOf i rs)
  signed : o.signs = true → o.nonce.toNat % 2 ^ keyDepth < legKeys ∧ slot.toNat ≤ o.until.toNat ∧ ∃ s path, SigOk H Q o.vk o.nonce.toNat (chain H (o.leg tx inst o.until)) s path
  program : o.signs = false → o.vk = markedKey H o.shapes o.terms o.a ∧ Q o.shapes rightsMark ∧ ChainIn H Q ⟨23#64, o.a, 0#64, 0#64⟩ (markedBlocks H o.shapes o.terms)

/-- Each of the owners from the number `i` on is. -/
def OwnsGood (H : Comp) (Q : Asked) (tx inst : Dg) (slot : Word) (rs : List Row) : Word → List RightOwner → Prop
  | _, [] => True
  | i, o :: l => o.Good H Q tx inst slot rs i ∧ OwnsGood H Q tx inst slot rs (i + 1#64) l

/-- The programs come first (`b`: one that signs was there), and either group is in rising order of its addresses' first words, above `w`. -/
def Rising : Bool → Word → List RightOwner → Prop
  | _, _, [] => True
  | b, w, o :: l => (b = true → o.signs = true) ∧ (o.signs = b → w.toNat < o.key.a.toNat) ∧ Rising o.signs o.key.a l

/-- What the record has of the owners from the number `i` on: each with the digest of its changes. -/
def pairsOf (H : Comp) (rs : List Row) : Word → List RightOwner → List Dg
  | _, [] => []
  | i, o :: l => o.key :: chain H (rightsOf i rs) :: pairsOf H rs (i + 1#64) l

def recordHead (number : Word) : Dg := ⟨26#64, number, 0#64, 0#64⟩
/-- **The record of a transaction's rights**, whose digest is its salt. -/
def saltBlocks (H : Comp) (number : Word) (os : List RightOwner) (rs : List Row) : List Dg := recordHead number :: pairsOf H rs 0#64 os

/-- The claims of the owners' legs. -/
def ownClaims (H : Comp) (tx inst : Dg) (slot : Word) (os : List RightOwner) : List Dg := os.map fun o => chain H (o.leg tx inst slot)

/-- The key of the account that a transaction of rights ends with. -/
def rightsKeyOf : Dg := ⟨28#64, 0#64, 0#64, 0#64⟩
/-- **Its address**: that of the plain account of this key, with the commitment zero and the number zero. -/
def rightsHome (H : Comp) : Dg := chain H (homeOf false rightsKeyOf Dg.zero Dg.zero 0#64)
/-- Its leg, which moves nothing. -/
def lastLeg (H : Comp) (tx inst : Dg) (count slot : Word) : List Dg := legOf tx (rightsHome H) Dg.zero 0#64 0#64 0#64 Dg.zero rightsKeyOf inst count slot

/-- A cell's word is within its bounds: the home's is minus an amount, and anybody else's an amount. -/
def Side (own : Bool) (x : Word) : Prop := (if own then 0#64 - x else x).toNat < lim

/-- The commitment of a cell of `o` with the word `n`. -/
def cellCom (o : Dg) (n : Word) : Dg := ⟨n, o.b, o.c, o.d⟩
/-- The address of the cell of `o` under the key `vk`. -/
def cellHome (vk o : Dg) : List Dg := homeOf false vk Dg.zero (cellCom o 0#64) o.a
/-- The address of the cell `r` of `o`. -/
def Row.key (H : Comp) (P : Permutation) (o : Dg) (r : Row) : Dg := chain H (cellHome (rightVk P r.home r.kind) o)
/-- The claim of a cell's leg, `o` being its owner. -/
def Row.leg (H : Comp) (P : Permutation) (tx inst : Dg) (slot : Word) (o : Dg) (r : Row) : List Dg :=
  legOf tx (r.key H P o) (cellCom o r.after) 0#64 0#64 0#64 (cellCom o r.before) (rightVk P r.home r.kind) inst r.nonce slot

/-- What the book checks of a cell. -/
structure Row.Good (H : Comp) (Q : Asked) (P : Permutation) (tx inst : Dg) (slot : Word) (o : Dg) (r : Row) : Prop where
  before : Side (decide (o = r.home)) r.before
  after : Side (decide (o = r.home)) r.after
  moves : r.units ≠ 0#64
  place : ChainIn H Q Dg.zero (cellHome (rightVk P r.home r.kind) o)
  leg : ChainIn H Q Dg.zero (r.leg H P tx inst slot o)

/-- The changes of one right stand together, and sum to zero: `s` is the sum so far of the right `kind` of `home`. -/
def RightSums : Dg → Word → Int → List Row → Prop
  | _, _, s, [] => s = 0
  | h, k, s, r :: l => if r.home = h ∧ r.kind = k then RightSums h k (s + (r.after.toInt - r.before.toInt)) l
    else s = 0 ∧ RightSums r.home r.kind (r.after.toInt - r.before.toInt) l

/-- What the changes `rs` do to the right `k` of `h`. -/
def sumOf (h : Dg) (k : Word) (rs : List Row) : Int := (rs.map fun r => if r.home = h ∧ r.kind = k then r.after.toInt - r.before.toInt else 0).sum

theorem runs_sum (h : Dg) (k : Word) : ∀ (rs : List Row) {h' : Dg} {k' : Word} {s : Int}, RightSums h' k' s rs → sumOf h k rs + (if h' = h ∧ k' = k then s else 0) = 0
  | [], h', k', s, e => by
    have e : s = 0 := e
    simp [sumOf, e]
  | r :: rs, h', k', s, e => by
    unfold RightSums at e
    have split_ : sumOf h k (r :: rs) = (if r.home = h ∧ r.kind = k then r.after.toInt - r.before.toInt else 0) + sumOf h k rs := by
      simp only [sumOf, List.map_cons, List.sum_cons]
    rw [split_]
    generalize r.after.toInt - r.before.toInt = d at e ⊢
    by_cases same : r.home = h' ∧ r.kind = k'
    · rw [ite_eq_left same] at e
      have ih := runs_sum h k rs e
      rw [same.1, same.2]
      by_cases at_ : h' = h ∧ k' = k
      · rw [ite_eq_left at_] at ih ⊢; rw [ite_eq_left at_]; omega
      · rw [ite_eq_right at_] at ih ⊢; rw [ite_eq_right at_]; omega
    · rw [ite_eq_right same] at e
      have ih := runs_sum h k rs e.2
      rw [e.1, ite_self]
      omega

/-- **The changes of every right sum to zero.** -/
theorem runs_zero {rs : List Row} (e : RightSums Dg.zero 0#64 0 rs) (h : Dg) (k : Word) : sumOf h k rs = 0 := by
  simpa using runs_sum h k rs e

/-- A cell as `StepRightsBook` has it. -/
def Row.movement (P : Permutation) (o : Dg) (r : Row) : StepRightsBook.Movement := ⟨⟨o, rightVk P r.home r.kind⟩, r.before, r.after, r.nonce⟩

/-! ## The program -/

/-- The 17 words of a block into the empty state. -/
def oneBlockM (l : List (W .u64)) (zero : W .u64) : SemM (List (W .u64)) := permW (l ++ List.replicate 8 zero)

def rightVkM (home : DW) (kind zero : W .u64) : SemM DW := do
  let c0 ← constW 0x5448474952475244#64
  let c1 ← constW 0x31762f0000000000#64
  let pad ← constW 0x1f#64
  let top ← constW 0x8000000000000000#64
  let a ← spillM 24 40 c1 (home.wires ++ [zero])
  let b ← spillM 40 24 zero [kind, pad]
  let x ← oneBlockM ([c0] ++ a ++ [zero] ++ b ++ List.replicate 7 zero ++ [top]) zero
  let d0 ← constW 0x1c#64
  let d1 ← constW 0x732d616e616c6f73#64
  let d2 ← constW 0x6f2e646572617571#64
  let d3 ← constW 0x726f702d676e6977#64
  let d4 ← constW 0x0000003231762f74#64
  let d5 ← constW 0x0008000000000000#64
  let e ← spillM 32 32 zero (home.wires ++ [zero])
  let f ← spillM 48 16 zero [kind, pad]
  let y ← oneBlockM ([d0, d1, d2, d3, d4] ++ e ++ [zero, d5] ++ f ++ List.replicate 2 zero ++ [top]) zero
  let i ← (headD x).a ||w top
  pure ⟨i, (headD y).b, (headD y).c, (headD y).d⟩

def rOwner : Nat := 3
def rRightsEnd : Nat := 4
def rVector : Nat := 5
def rCell : Nat := 6

/-- `5`: the changes of one owner, a cell a lane. Carried are the chain so far and the owner's number. The result is a pointer to the digest. -/
def vectorProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let v : DW := dwAt 2
  let i ← carryInW 4
  let zero ← constW 0#64
  let one ← constW 1#64
  let home ← readD p
  let p₁ ← addKW p 2#64
  let (kind, before) ← consReadW p₁.toConsPtr
  let p₂ ← addKW p 3#64
  let (after, _) ← consReadW p₂.toConsPtr
  let p₃ ← addKW p 4#64
  let (who, _) ← consReadW p₃.toConsPtr
  let d ← after -w before
  let w ← chainM v [home, ⟨kind, d, zero, zero⟩]
  let own ← who === i
  let v' ← muxD own w v
  let n' ← n -w one
  let more ← neZeroW n'
  let r ← withGuard more (do
    let self ← constW (BitVec.ofNat 64 rVector)
    let p' ← addKW p 6#64
    callNextW self p' n' (v'.wires ++ [i]))
  let done ← ~w more
  let e ← withGuard done (allocD v')
  muxW more r e.fromHashPtr

/-- `3`: the leg of an owner. At `p`: the account, the commitments after and before, the key; `(lamports, asset)`, `(amount, count)`, `(whether it is signed here, the
signature's salt)`, `(signature, siblings of the one-time key)`; the digest of the program's shapes before the mark, and its terms. Carried are the chain of claims, the instance, the chain of the
record, that of the accounts' names, where the claims are to be when the programs' are over, the owner's number, the first word of the address before, and whether that one signed. -/
def ownerProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let acc : DW := dwAt 2
  let inst : DW := dwAt 6
  let salt : DW := dwAt 10
  let names : DW := dwAt 14
  let pre : DW := dwAt 18
  let i ← carryInW 20
  let last ← carryInW 21
  let was ← carryInW 22
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let four ← constW 4#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let tx ← readD zero
  let (rows, m) ← consReadW two.toConsPtr
  let (slot, _) ← consReadW four.toConsPtr
  let key ← readD p
  let p₁ ← addKW p 2#64
  let com ← readD p₁
  let p₂ ← addKW p 4#64
  let before ← readD p₂
  let p₃ ← addKW p 6#64
  let vk ← readD p₃
  let p₄ ← addKW p 8#64
  let (d0, a) ← consReadW p₄.toConsPtr
  let p₅ ← addKW p 9#64
  let (d1, nonce) ← consReadW p₅.toConsPtr
  let p₆ ← addKW p 10#64
  let (how, ssalt) ← consReadW p₆.toConsPtr
  let p₇ ← addKW p 11#64
  let (sig, ksib) ← consReadW p₇.toConsPtr
  let p₈ ← addKW p 12#64
  let shapes ← readD p₈
  let p₉ ← addKW p 14#64
  let terms ← readD p₉
  let u ← chainM z [tx, key, com, ⟨d0, a, d1, zero⟩, before, vk, inst]
  let y ← hashD u ⟨one, nonce, slot, zero⟩
  let vec ← constW (BitVec.ofNat 64 rVector)
  let q ← callW vec rows m (z.wires ++ [i])
  let v ← readD q
  let signs ← bit0W how
  let _ ← withGuard signs (do
    requireLeW slot shapes.a
    let m ← hashD u ⟨one, nonce, shapes.a, zero⟩
    signedM m vk nonce ssalt sig ksib zero legKeys)
  let runs ← ~w signs
  -- The programs come first, and each group rises.
  let old ← bit0W was
  let new ← ~w old
  let first ← signs &&w new
  let more₀ ← ~w first
  let _ ← withGuard first (sameD acc pre)
  let _ ← withGuard more₀ (requireLtW last key.a)
  let late ← runs &&w old
  let fine ← ~w late
  requireW fine
  let mark ← constW 27#64
  let head ← constW 23#64
  let tail ← constW 19#64
  let _ ← withGuard runs (do
    let list ← hashD shapes ⟨mark, zero, zero, zero⟩
    let k ← chainM ⟨head, a, zero, zero⟩ ([list, terms] ++ List.replicate keyDepth ⟨tail, zero, zero, zero⟩)
    sameD k vk)
  let acc' ← hashD acc y
  let salt' ← chainM salt [key, v]
  let names' ← hashD names key
  let i' ← i +w one
  let n' ← n -w one
  let more ← neZeroW n'
  let r ← withGuard more (do
    let self ← constW (BitVec.ofNat 64 rOwner)
    let p' ← addKW p 16#64
    callNextW self p' n' (acc'.wires ++ inst.wires ++ salt'.wires ++ names'.wires ++ pre.wires ++ [i', key.a, how]))
  let done ← ~w more
  let e ← withGuard done (do
    let _ ← withGuard runs (sameD acc' pre)
    let ten ← constW 10#64
    let s ← readD ten
    sameD salt' s
    let cell ← constW (BitVec.ofNat 64 rCell)
    callW cell rows m (acc'.wires ++ inst.wires ++ names'.wires ++ z.wires ++ [zero, zero]))
  muxW more r e

-- It is long, and Lean would run it wherever a theorem names the book.
attribute [irreducible] ownerProg

/-- `6`: a cell. At `p`: the right's home; `(kind, the word before)`, `(the word after, count)`, `(the owner's number, _)`. Carried beside the chains of claims and of names and the instance are the right
that the cell before was of, and the sum of its changes. -/
def cellProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let acc : DW := dwAt 2
  let inst : DW := dwAt 6
  let names : DW := dwAt 10
  let last : DW := dwAt 14
  let k₀ ← carryInW 16
  let s₀ ← carryInW 17
  let zero ← constW 0#64
  let one ← constW 1#64
  let three ← constW 3#64
  let four ← constW 4#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let tx ← readD zero
  let (owners, count) ← consReadW three.toConsPtr
  let (slot, _) ← consReadW four.toConsPtr
  let home ← readD p
  let p₁ ← addKW p 2#64
  let (kind, before) ← consReadW p₁.toConsPtr
  let p₂ ← addKW p 3#64
  let (after, nonce) ← consReadW p₂.toConsPtr
  let p₃ ← addKW p 4#64
  let (who, _) ← consReadW p₃.toConsPtr
  -- Its owner is one of those whose legs are above.
  requireLtW who count
  let t ← shlW who 4
  let at_ ← owners +w t
  let o ← readD at_
  -- The bounds.
  let own ← eqD o home
  let nb ← zero -w before
  let na ← zero -w after
  let b ← muxW own nb before
  amountM b
  let c ← muxW own na after
  amountM c
  let d ← after -w before
  let moves ← neZeroW d
  requireW moves
  -- The sum of the changes of its right.
  let e₁ ← eqD home last
  let e₂ ← kind === k₀
  let same ← e₁ &&w e₂
  let base ← muxW same s₀ zero
  let ends ← muxW same zero s₀
  requireEqW ends zero
  let s ← base +w d
  smallM s
  -- The claim.
  let vk ← rightVkM home kind zero
  let five ← constW tagPlain
  let key ← chainM z [vk, z, ⟨zero, o.b, o.c, o.d⟩, ⟨five, o.a, zero, zero⟩]
  let y ← chainM z [tx, key, ⟨after, o.b, o.c, o.d⟩, z, ⟨before, o.b, o.c, o.d⟩, vk, inst, ⟨one, nonce, slot, zero⟩]
  let acc' ← hashD acc y
  let names' ← hashD names key
  let n' ← n -w one
  let more ← neZeroW n'
  let r ← withGuard more (do
    let self ← constW (BitVec.ofNat 64 rCell)
    let p' ← addKW p 6#64
    callNextW self p' n' (acc'.wires ++ inst.wires ++ names'.wires ++ home.wires ++ [kind, s]))
  let done ← ~w more
  let e ← withGuard done (do
    requireEqW s zero
    callW four zero zero (acc'.wires ++ inst.wires ++ names'.wires))
  muxW more r e

/-- `4`: the last account's leg, and the transaction is of the names; and the chain of claims after it, and the outputs: a zero, and the transaction. -/
def rightsEndProg : SemM (W .u64) := do
  let acc : DW := dwAt 2
  let inst : DW := dwAt 6
  let names : DW := dwAt 10
  let zero ← constW 0#64
  let one ← constW 1#64
  let four ← constW 4#64
  let five ← constW 5#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let tx ← readD zero
  let (slot, _) ← consReadW four.toConsPtr
  let (count, _) ← consReadW five.toConsPtr
  let k ← constW 28#64
  let plain ← constW tagPlain
  let vk : DW := ⟨k, zero, zero, zero⟩
  let key ← chainM z [vk, z, z, ⟨plain, zero, zero, zero⟩]
  let x ← hashD names key
  sameD x tx
  let y ← chainM z [tx, key, z, z, z, vk, inst, ⟨one, count, slot, zero⟩]
  let acc' ← hashD acc y
  let root ← allocD acc'
  let c4 ← consAllocW tx.d zero
  let c3 ← consAllocW tx.c c4.fromConsPtr
  let c2 ← consAllocW tx.b c3.fromConsPtr
  let c1 ← consAllocW tx.a c2.fromConsPtr
  let c0 ← consAllocW zero c1.fromConsPtr
  let ret ← consAllocW root.fromHashPtr c0.fromConsPtr
  pure ret.fromConsPtr

/-- `0`: carried are the chain of claims before, and the instance. There is a cell, and an owner. -/
def rightsEntryProg : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let inst : DW := dwAt 6
  let zero ← constW 0#64
  let two ← constW 2#64
  let three ← constW 3#64
  let four ← constW 4#64
  let six ← constW 6#64
  let eight ← constW 8#64
  let ten ← constW 10#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let (_, m) ← consReadW two.toConsPtr
  let (p, n) ← consReadW three.toConsPtr
  let (_, number) ← consReadW four.toConsPtr
  let up ← readD six
  let prior ← readD eight
  let salt ← readD ten
  let u ← neZeroW m
  requireW u
  let w ← neZeroW n
  requireW w
  let tag ← constW 26#64
  let head ← hashD z ⟨tag, number, zero, zero⟩
  let h ← hashD salt up
  let names ← hashD z h
  callW three p n (prior.wires ++ inst.wires ++ head.wires ++ names.wires ++ pre.wires ++ [zero, zero, zero])

def rightsEntrySrc : SemSrc := SemM.regionC 0 "ssq_rights" 1 8 rightsEntryProg
def ownerSrc : SemSrc := SemM.regionC rOwner "ssq_right_owner" 1 23 ownerProg
def rightsEndSrc : SemSrc := SemM.regionC rRightsEnd "ssq_rights_end" 1 12 rightsEndProg
def vectorSrc : SemSrc := SemM.regionC rVector "ssq_right_vector" 1 5 vectorProg
def cellSrc : SemSrc := SemM.regionC rCell "ssq_right_cell" 1 18 cellProg

/-- **The book of the claims of one transaction that moves rights.** Regions `1` and `2` are the step book's: of a tree's path, and of a one-time signature's chains. -/
def rightsBook : SemBook where
  name := "solana_squared_rights"
  hashKind := .turboShake12
  rootMode := .arenaHashPtr
  srcs := [rightsEntrySrc, climbSrc, sigSrc, ownerSrc, rightsEndSrc, vectorSrc, cellSrc]

/-- The instance; a zero, and the transaction. -/
def rightsAbi : StateAbi := ⟨4, 5⟩

#assert_std_axioms runs_sum runs_zero

end PanZk.Zkvm.SolanaSquared.Book
