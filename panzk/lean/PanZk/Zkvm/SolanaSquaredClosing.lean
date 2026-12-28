-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredFold
import PanZk.Zkvm.SolanaSquaredBook.ClosedProgram
import PanZk.Zkvm.SolanaSquaredSbpfClosing

/-!
# A batch and the proofs of what it claims, as one proof

A batch's proof names by one digest what it leaves to be shown. A claim that an account's key takes a leg may itself be shown by a proof: of a
market's run of orders, say. The book here verifies the proof of a batch, or of a fold of batches, and beside it the proofs of its claims, and
states the same span with the claims that are left: with none, it is a proof of a batch without claims, and whoever checks it holds nothing else.

It is made of the fold's parts (`SolanaSquaredFold`): the one verifier of every shape, the keys, which are the fold's own list, and the
statement of a span. So a fold takes closings and a closing takes folds and closings, in any order and to any depth. New are the lanes of the claims, one a claim, in the batch's order. A
lane hashes its claim into a chain from zero, which has to end in the batch's digest, and either leaves the claim, hashing it into the chain of those left, or shows it (`provedProg`), or shows a
market's leg with the legs of the orders it filled (`tradedProg`), or the leg of a ledger inside this one by the proof of what that ledger did (`belowProg`).

**A key that is a program** (`provenKey`) names what may be a proof under it: the hash of a list of descriptors' names, each of proofs of one
program in one room; four words of terms; and the asset of its second port. A proof of one of those shapes takes the account's leg
when its statement is of a run from the commitment before to the commitment after, on the terms, whose outputs after the first are what the
account gained in lamports and in the asset. That is the statement of a venue's book (`ProofFission`). The key names shapes and no
program of this book, so a new program needs no new book here, and nobody's leave.

**Orders.** Who trades with a market signs an order and not its leg (`SolanaSquaredBook/SignedOrders`): what it is paid is known when the batch is made. A proof
of that book shows the legs of all orders of one transaction on one market, and its outputs name them with what each was paid. The lane takes it with the
market's leg after them, when the market's proof has the same orders with the same payments as its first and last output, in the same transaction and of the
same asset. The shape of the proofs of that book is the third of the keys: a batch's owners are safe only if whoever checks this knows them.

**Rights.** What makes a cell of a bearer right (`SolanaSquaredBook/SignedRights`) move rightly is the whole of its transaction, so one proof shows the legs of the owners who sign and all the cells, and the lane
takes it. Its shape is the fourth of the keys.

**A ledger inside a ledger** is an account whose commitment is the ledger's root (`SolanaSquaredBook/ChildSettles`). Its key (`ledgerKey`) names these keys, so a leg of it is shown by any proof
of the same tree that leaves nothing to be claimed: a batch of that ledger, a fold of its batches, or a closing over the legs of the ledgers inside it. The lane compares what L1 compares when it is
shown such a proof itself (`LegFits`).

**What is hidden from whom.** The proofs that are verified here hide nothing: whoever makes this proof is given a leg's whole proof, and learns what
its maker does not hide by other means. Whoever receives a hiding proof of this run learns its statement.
-/

namespace PanZk.Zkvm.SolanaSquared.Closing

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book (Word Dg DW readD allocD sameD hashD chainM dwAt keyDepth eqD muxD amountM)
open PanZk.Zkvm.SolanaSquared.Fold

set_option autoImplicit false

/-! ## The regions' numbers: after the verifier's nine, and those of claims last -/

def entryId : Nat := 9
def chainId : Nat := 10
def enteredId : Nat := 11
def exitedId : Nat := 12
def leftId : Nat := 13
def provedId : Nat := 14
def doneId : Nat := 15
def tradedId : Nat := 16
def belowId : Nat := 17
def boundId : Nat := 18
def rightsId : Nat := 19
def pairedId : Nat := 21

/-! ## The lanes of claims -/

/-- Call the lane of the next claim, whose number is the first word of cell `p`; its record starts two cells on. Carried are the chain of the
claims so far, where it has to end, the chain of those left, the instance, and the hash of the keys. -/
def nextM (p : W .u64) (acc target left inst keys : DW) : SemM (W .u64) := do
  let t ← consReadW p.toConsPtr
  let b ← constW (BitVec.ofNat 64 exitedId)
  requireLtW b t.1
  let q ← addKW p 2#64
  callW t.1 q q (acc.wires ++ target.wires ++ left.wires ++ inst.wires ++ keys.wires)

/-- `13`: a claim that is left. At `p`: its digest. -/
def leftProg : SemM (W .u64) := do
  let p ← arg0W
  let y ← readD p
  let acc ← hashD (dwAt 2) y
  let left ← hashD (dwAt 10) y
  let q ← addKW p 2#64
  nextM q acc (dwAt 6) left (dwAt 14) (dwAt 18)

/-- Where the digest of a key that is a program starts: a block of its own, with the asset of its second port. -/
def provenHead (asset : Word) : Dg := ⟨18#64, asset, 0#64, 0#64⟩

/-- The block that such a digest ends with, as many times as a tree of one-time keys has levels. -/
def provenTail : Dg := ⟨19#64, 0#64, 0#64, 0#64⟩

/-- The blocks of `provenKey` after its head. -/
def provenBlocks (names terms : Dg) : List Dg := [names, terms] ++ List.replicate keyDepth provenTail

/-- **The key of an account whose legs are shown by proofs**: `names` is the hash of the names of the descriptors a proof may be of. Its digest
starts at a block of its own and ends in as many blocks of another as a tree of one-time keys has levels, so no path of that many levels
leads from it to a one-time key (`provenKey_is_not_one`): nobody signs for such an account, whatever its maker put in the list. -/
def provenKey (H : Book.Comp) (names terms : Dg) (asset : Word) : Dg := Book.chainFrom H (provenHead asset) (provenBlocks names terms)

/-- Where the key of a program that is told where it is starts: a block of another kind than `provenHead`, so that no lane takes a leg of one for a leg of the other. -/
def boundHead (asset : Word) : Dg := ⟨23#64, asset, 0#64, 0#64⟩

/-- **The key of an account whose legs are shown by proofs that say where they are**: `provenKey`, of the other kind. Its programs state the transaction, the account's count, the slot, the account and the instance after the
account's gains (`boundProg`): what they show may depend on who else the transaction pays. -/
def boundKey (H : Book.Comp) (names terms : Dg) (asset : Word) : Dg := Book.chainFrom H (boundHead asset) (provenBlocks names terms)

/-- Where the key of a program that pays a companion leg starts: a block of another kind than `provenHead` (`18`) and `boundHead` (`23`), so no single-claim lane takes a leg of it without checking the companion leg. -/
def pairedHead (asset : Word) : Dg := ⟨24#64, asset, 0#64, 0#64⟩

/-- **The key of an account whose legs are shown by proofs paired with a kept companion leg**: `boundKey`, of kind `24`. Its programs state `Where` (outputs 3..17) and the companion account `peer` and native lamports `paid`
(outputs 17..22); `pairedProg` checks that the immediately following claim is a leg of `peer` in the same transaction, instance and slot receiving `+paid` native lamports and no other asset, leaving that claim in `left` for L1. -/
def pairedKey (H : Book.Comp) (names terms : Dg) (asset : Word) : Dg := Book.chainFrom H (pairedHead asset) (provenBlocks names terms)

/-- The names at the cells from `first` on, `count` of them, hash to `names`; the result is the one with the number `j`. -/
def namedM (names : DW) (z : DW) (j first count : W .u64) : SemM DW := do
  requireLtW j count
  let k ← constW (BitVec.ofNat 64 chainId)
  let r ← callW k first count (z.wires ++ z.wires)
  let e ← consReadW r.toConsPtr
  let x ← readD e.1
  sameD x names
  let t ← j +w j
  let c ← first +w t
  readD c

/-- A part of the heap whose proof was checked, of a shape with one of the names that hash to `names`: where its out record is. The cell `p` has the part's base and the number of its
name, and the next where the names are and how many. -/
def takenM (p : W .u64) (names z : DW) : SemM (W .u64) := do
  let b ← consReadW p.toConsPtr
  let q ← addKW p 1#64
  let l ← consReadW q.toConsPtr
  let want ← namedM names z b.2 l.1 l.2
  let o ← childM b.1
  let name ← fourM (fun i => wordM o (0 + i)) 0
  sameD name want
  pure o

/-- A leg that a proof shows, as wires: the claim, the transaction, the account, the asset, and the proof's out record. -/
structure LegW where
  y : DW
  tx : DW
  key : DW
  asset : W .u64
  nonce : W .u64
  slot : W .u64
  out : W .u64

/-- A leg that a proof shows, under a key of the kind `kind`. At `p`: the transaction, the account, the commitment after, `(lamports, asset)`, `(amount, _)`, the commitment before, `(count, slot)`, a cell that is not
read; the hash of the key's names, its terms; and the proof (`takenM`). The proof is of one of the key's shapes, from the one commitment to the other, on the
terms, and says what the account gained. Neither the proof nor anybody's signature says the count: whoever makes the batch does, and the step book takes one of the generation the account is
in and no other (`Book.MayBe`), so no such leg brings an account to its end (`Book.always_a_next`). -/
def legM (kind : Word) (p : W .u64) (inst : DW) : SemM LegW := do
  let zero ← constW 0#64
  let one ← constW 1#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let tx ← readD p
  let p₁ ← addKW p 2#64
  let key ← readD p₁
  let p₂ ← addKW p 4#64
  let com ← readD p₂
  let p₃ ← addKW p 6#64
  let (d0, a) ← consReadW p₃.toConsPtr
  let p₄ ← addKW p 7#64
  let (d1, _) ← consReadW p₄.toConsPtr
  let p₅ ← addKW p 8#64
  let before ← readD p₅
  let p₆ ← addKW p 10#64
  let (nonce, slot) ← consReadW p₆.toConsPtr
  let p₇ ← addKW p 12#64
  let names ← readD p₇
  let p₈ ← addKW p 14#64
  let terms ← readD p₈
  let head ← constW kind
  let tail ← constW 19#64
  let vk ← chainM ⟨head, a, zero, zero⟩ ([names, terms] ++ List.replicate keyDepth ⟨tail, zero, zero, zero⟩)
  let y ← chainM z [tx, key, com, ⟨d0, a, d1, zero⟩, before, vk, inst, ⟨one, nonce, slot, zero⟩]
  let p₉ ← addKW p 16#64
  let o ← takenM p₉ names z
  let pre ← fourM (fun i => wordM o (nameWords + i)) preAt
  sameD pre before
  let post ← fourM (fun i => wordM o (nameWords + i)) settledAt
  sameD post com
  let args ← fourM (fun i => wordM o (nameWords + i)) instAt
  sameD args terms
  let g0 ← wordM o (nameWords + (outsAt + 1))
  requireEqW g0 d0
  let g1 ← wordM o (nameWords + (outsAt + 2))
  requireEqW g1 d1
  pure ⟨y, tx, key, a, nonce, slot, o⟩

/-- `14`: a leg that a proof shows (`legM`). -/
def provedProg : SemM (W .u64) := do
  let p ← arg0W
  let l ← legM 18#64 p (dwAt 14)
  let acc ← hashD (dwAt 2) l.y
  let q ← addKW p 18#64
  nextM q acc (dwAt 6) (dwAt 10) (dwAt 14) (dwAt 18)

/-- `18`: a leg that a proof shows which says where it is (`boundKey`): its outputs after the gains are the transaction, the count, the slot, the account and the instance, and they are the claim's. So a
program that lets value out names who is paid, and whoever makes the batch cannot put its proof into a transaction that pays another, nor show two legs by it: no two of an account have one count. -/
def boundProg : SemM (W .u64) := do
  let p ← arg0W
  let l ← legM 23#64 p (dwAt 14)
  let tx ← fourM (fun i => wordM l.out (nameWords + i)) (outsAt + 3)
  sameD tx l.tx
  let nonce ← wordM l.out (nameWords + (outsAt + 7))
  requireEqW nonce l.nonce
  let slot ← wordM l.out (nameWords + (outsAt + 8))
  requireEqW slot l.slot
  let key ← fourM (fun i => wordM l.out (nameWords + i)) (outsAt + 9)
  sameD key l.key
  let inst ← fourM (fun i => wordM l.out (nameWords + i)) (outsAt + 13)
  sameD inst (dwAt 14)
  let acc ← hashD (dwAt 2) l.y
  let q ← addKW p 18#64
  nextM q acc (dwAt 6) (dwAt 10) (dwAt 14) (dwAt 18)

/-- `16`: orders on a market, and the market's leg, which is the claim after theirs. At `p`: the proof of the orders' legs (`takenM`), and the market's leg (`legM`). The first proof goes
from the chain of claims so far to the one with the orders' legs, for this instance. The two proofs have as many orders, of one digest, and the first says that they are of the
leg's transaction, account and asset. -/
def tradedProg : SemM (W .u64) := do
  let p ← arg0W
  let zero ← constW 0#64
  let which ← consReadW p.toConsPtr
  let orders ← constW (BitVec.ofNat 64 ordersKey)
  requireEqW which.2 orders
  let o ← takenM p (dwAt 18) ⟨zero, zero, zero, zero⟩
  let pre ← fourM (fun i => wordM o (nameWords + i)) preAt
  sameD pre (dwAt 2)
  let args ← fourM (fun i => wordM o (nameWords + i)) instAt
  sameD args (dwAt 14)
  let mid ← fourM (fun i => wordM o (nameWords + i)) settledAt
  let count ← wordM o (nameWords + outsAt)
  let tx ← fourM (fun i => wordM o (nameWords + i)) (outsAt + 1)
  let market ← fourM (fun i => wordM o (nameWords + i)) (outsAt + 5)
  let asset ← wordM o (nameWords + (outsAt + 9))
  let slips ← fourM (fun i => wordM o (nameWords + i)) (outsAt + 10)
  let p₁ ← addKW p 2#64
  let l ← legM 18#64 p₁ (dwAt 14)
  sameD l.tx tx
  sameD l.key market
  requireEqW l.asset asset
  let count' ← wordM l.out (nameWords + outsAt)
  requireEqW count' count
  let slips' ← fourM (fun i => wordM l.out (nameWords + i)) (outsAt + 3)
  sameD slips' slips
  let acc ← hashD mid l.y
  let q ← addKW p 20#64
  nextM q acc (dwAt 6) (dwAt 10) (dwAt 14) (dwAt 18)

/-- `19`: the claims of a transaction that moves bearer rights: of its owners that sign, of the cells, and of the account it ends with. At `p`: a proof of them (`takenM`), whose shape is the one that the keys have for such proofs. It goes from
the chain of claims so far to the one with these, for this instance. The legs of the owners that are programs are the claims before, and have lanes of their own; the proof says which they are. -/
def rightsProg : SemM (W .u64) := do
  let p ← arg0W
  let zero ← constW 0#64
  let which ← consReadW p.toConsPtr
  let rights ← constW (BitVec.ofNat 64 rightsKey)
  requireEqW which.2 rights
  let o ← takenM p (dwAt 18) ⟨zero, zero, zero, zero⟩
  let pre ← fourM (fun i => wordM o (nameWords + i)) preAt
  sameD pre (dwAt 2)
  let args ← fourM (fun i => wordM o (nameWords + i)) instAt
  sameD args (dwAt 14)
  let acc ← fourM (fun i => wordM o (nameWords + i)) settledAt
  let q ← addKW p 2#64
  nextM q acc (dwAt 6) (dwAt 10) (dwAt 14) (dwAt 18)

/-- `pairedId` (21): a leg under a `pairedKey` together with the claim immediately after it, which stays in `left` for L1. At `p`: the `pairedKey` leg (`legM 24#64`, 18 cells `p..p+18`), then the companion claim's commitment after (`p+18`),
commitment before (`p+20`), key (`p+22`), `(nonce₁, _)` (`p+24`), and one pad cell (`p+25`). Checks `Where` (outputs 3..17) and reads `peer` (outputs 17..21) and `paid` (output 21), opens the companion leg in the same transaction,
instance and slot for `peer` gaining `+paid` native lamports and no other asset, consumes both claims from `acc`, and pushes the companion claim onto `left`. -/
def pairedProg : SemM (W .u64) := do
  let p ← arg0W
  let zero ← constW 0#64
  let one ← constW 1#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let l ← legM 24#64 p (dwAt 14)
  let tx ← fourM (fun i => wordM l.out (nameWords + i)) (outsAt + 3)
  sameD tx l.tx
  let nonce ← wordM l.out (nameWords + (outsAt + 7))
  requireEqW nonce l.nonce
  let slot ← wordM l.out (nameWords + (outsAt + 8))
  requireEqW slot l.slot
  let key ← fourM (fun i => wordM l.out (nameWords + i)) (outsAt + 9)
  sameD key l.key
  let inst ← fourM (fun i => wordM l.out (nameWords + i)) (outsAt + 13)
  sameD inst (dwAt 14)
  let peer ← fourM (fun i => wordM l.out (nameWords + i)) (outsAt + 17)
  let paid ← wordM l.out (nameWords + (outsAt + 21))
  let p₁ ← addKW p 18#64
  let com₁ ← readD p₁
  let p₂ ← addKW p 20#64
  let before₁ ← readD p₂
  let p₃ ← addKW p 22#64
  let vk₁ ← readD p₃
  let p₄ ← addKW p 24#64
  let (nonce₁, _) ← consReadW p₄.toConsPtr
  let y₁ ← chainM z [l.tx, peer, com₁, ⟨paid, zero, zero, zero⟩, before₁, vk₁, dwAt 14, ⟨one, nonce₁, l.slot, zero⟩]
  let acc₁ ← hashD (dwAt 2) l.y
  let acc₂ ← hashD acc₁ y₁
  let left₁ ← hashD (dwAt 10) y₁
  let q ← addKW p 26#64
  nextM q acc₂ (dwAt 6) left₁ (dwAt 14) (dwAt 18)

/-! ## A ledger inside this one -/

/-- `11`: the entries that a ledger inside this one took in, one a lane: at `p` three digests, to whom, the data, and `⟨1, lamports, 0, 0⟩`; `arg1` are left. Carried are the digest so far and the lamports so
far. The last lane returns a cell with a pointer to the digest and the lamports. -/
def enteredProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let d : DW := dwAt 2
  let s ← carryInW 4
  let zero ← constW 0#64
  let one ← constW 1#64
  let self ← constW (BitVec.ofNat 64 enteredId)
  let more ← neZeroW n
  let r ← withGuard more (do
    let to ← readD p
    let p₁ ← addKW p 2#64
    let data ← readD p₁
    let p₂ ← addKW p 4#64
    let x ← readD p₂
    sameD x ⟨one, x.b, zero, zero⟩
    amountM x.b
    let e ← chainM d [to, data, x]
    let s' ← s +w x.b
    amountM s'
    let p' ← addKW p 6#64
    let n' ← n -w one
    callNextW self p' n' (e.wires ++ [s']))
  let last ← ~w more
  let e ← withGuard last (do
    let q ← allocD d
    consAllocW q.fromHashPtr s)
  muxW more r (⟨e.id⟩ : W .u64)

/-- `12`: the exits that it paid, one a lane: at `p` four digests, to whom, the data, `⟨2, lamports, 0, 0⟩`, and what is owed after it. Carried are the digest so far, the lamports so far, what is owed of
those that go on up (`owed`), the one account here that lamports may land in, and whether they may. -/
def exitedProg : SemM (W .u64) := do
  let p ← arg0W
  let n ← arg1W
  let d : DW := dwAt 2
  let s ← carryInW 4
  let up : DW := dwAt 7
  let home : DW := dwAt 11
  let may ← carryInW 13
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let eight ← constW 8#64
  let landing ← constW 17#64
  let self ← constW (BitVec.ofNat 64 exitedId)
  let more ← neZeroW n
  let r ← withGuard more (do
    let to ← readD p
    let p₁ ← addKW p 2#64
    let data ← readD p₁
    let p₂ ← addKW p 4#64
    let x ← readD p₂
    let p₃ ← addKW p 6#64
    let rest ← readD p₃
    sameD x ⟨two, x.b, zero, zero⟩
    amountM x.b
    let lands ← eqD data ⟨landing, zero, zero, zero⟩
    let there ← eqD to home
    let m ← neZeroW may
    let good ← there &&w m
    let goes ← ~w lands
    let ok ← goes ||w good
    requireW ok
    let w₁ ← hashD ⟨eight, x.b, zero, zero⟩ rest
    let w₂ ← hashD data w₁
    let w₃ ← hashD to w₂
    let was ← muxD lands up w₃
    sameD was up
    let next ← muxD lands up rest
    let e ← chainM d [to, data, x]
    let s' ← s +w x.b
    amountM s'
    let p' ← addKW p 8#64
    let n' ← n -w one
    callNextW self p' n' (e.wires ++ [s'] ++ next.wires ++ home.wires ++ [may]))
  let last ← ~w more
  let e ← withGuard last (do
    sameD up ⟨zero, zero, zero, zero⟩
    let q ← allocD d
    consAllocW q.fromHashPtr s)
  muxW more r (⟨e.id⟩ : W .u64)

/-- Where the key of a ledger's account starts: a block of its own. -/
def ledgerHead : Dg := ⟨20#64, 0#64, 0#64, 0#64⟩

/-- **The key of the account of a ledger inside another**: `program` is the digest of the step book and of the keys under which L1 checks proofs itself, and `keys` that of the keys here. It ends as `provenKey`
does, so nobody signs for it. -/
def ledgerKey (H : Book.Comp) (program keys : Dg) : Dg := Book.chainFrom H ledgerHead ([program, keys] ++ List.replicate keyDepth provenTail)

/-- The proof of a span of a ledger. At `p`: where its part of the heap is, and the number of its key; and in the next cell where the keys' names are and how many. The keys are this proof's; the child is of a batch, a
fold or a closing. -/
def spanM (p : W .u64) (keys z : DW) : SemM Stated := do
  let b ← consReadW p.toConsPtr
  let q ← addKW p 1#64
  let l ← consReadW q.toConsPtr
  let _ ← namedM keys z b.2 l.1 l.2
  let o ← childM b.1
  let q ← keyM o b.2 l.1 l.2 keys
  statementM o q

/-- `17`: the leg of the account of a ledger inside this one. At `p`: the proof of what it did (`spanM`); the program's digest; the account; `(number, count)`; `(slot, i)`; where the accounts of the transaction are and
how many, the account being the number `i` of them; `(h, _)`, the number of the account that lamports land in; where the entries are and how many; the same of the exits; and what is owed of those that go on up. -/
def belowProg : SemM (W .u64) := do
  let p ← arg0W
  let inst : DW := dwAt 14
  let keys : DW := dwAt 18
  let zero ← constW 0#64
  let one ← constW 1#64
  let two ← constW 2#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let st ← spanM p keys z
  let p₁ ← addKW p 2#64
  let program ← readD p₁
  let p₂ ← addKW p 4#64
  let key ← readD p₂
  let p₃ ← addKW p 6#64
  let u ← consReadW p₃.toConsPtr
  let p₄ ← addKW p 7#64
  let w ← consReadW p₄.toConsPtr
  let p₅ ← addKW p 8#64
  let t ← consReadW p₅.toConsPtr
  let p₆ ← addKW p 9#64
  let h ← consReadW p₆.toConsPtr
  let p₇ ← addKW p 10#64
  let ds ← consReadW p₇.toConsPtr
  let p₈ ← addKW p 11#64
  let es ← consReadW p₈.toConsPtr
  let p₉ ← addKW p 12#64
  let up ← readD p₉
  -- Which ledger it is, and that it leaves nothing.
  let c13 ← constW 13#64
  let name ← chainM z [inst, key, ⟨c13, zero, zero, zero⟩]
  sameD st.inst name
  sameD st.claims z
  -- The accounts of the transaction.
  requireLtW w.2 t.2
  let i₂ ← w.2 +w w.2
  let a ← t.1 +w i₂
  let own ← readD a
  sameD own key
  requireLtW h.1 t.2
  let h₂ ← h.1 +w h.1
  let b ← t.1 +w h₂
  let home ← readD b
  let same ← eqD home key
  let other ← ~w same
  let pair ← eqW t.2 two
  let may ← pair &&w other
  let may ← muxW may one zero
  -- What it took in and paid.
  let k₁ ← constW (BitVec.ofNat 64 enteredId)
  let r₁ ← callW k₁ ds.1 ds.2 (z.wires ++ [zero])
  let e₁ ← consReadW r₁.toConsPtr
  let d₁ ← readD e₁.1
  sameD d₁ st.deposits
  let k₂ ← constW (BitVec.ofNat 64 exitedId)
  let r₂ ← callW k₂ es.1 es.2 (z.wires ++ [zero] ++ up.wires ++ home.wires ++ [may])
  let e₂ ← consReadW r₂.toConsPtr
  let d₂ ← readD e₂.1
  sameD d₂ st.exits
  let gain ← e₁.2 -w e₂.2
  -- The transaction, the account's key, and the leg.
  let c16 ← constW 16#64
  let salt ← chainM z [st.deposits, st.exits, ⟨c16, u.1, zero, zero⟩]
  let head ← hashD salt up
  let start ← hashD z head
  let k₃ ← constW (BitVec.ofNat 64 chainId)
  let r₃ ← callW k₃ t.1 t.2 (start.wires ++ start.wires)
  let e₃ ← consReadW r₃.toConsPtr
  let tx ← readD e₃.1
  let c20 ← constW 20#64
  let c19 ← constW 19#64
  let vk ← chainM ⟨c20, zero, zero, zero⟩ ([program, keys] ++ List.replicate keyDepth ⟨c19, zero, zero, zero⟩)
  let y ← chainM z [tx, key, st.post, ⟨gain, zero, zero, zero⟩, st.pre, vk, inst, ⟨one, u.2, w.1, zero⟩]
  let acc ← hashD (dwAt 2) y
  let q ← addKW p 14#64
  nextM q acc (dwAt 6) (dwAt 10) inst keys

/-- `15`: every claim had its lane. The result is a pointer to the digest of those left. -/
def doneProg : SemM (W .u64) := do
  sameD (dwAt 2) (dwAt 6)
  let l ← allocD (dwAt 10)
  pure l.fromHashPtr

/-! ## The entry -/

/-- The entry: carried are the root before, the instance and the hash of the keys unless it is `fixed`. The heap starts as that of a fold of one child
does, with cell `1` for where the claims' records are. The outputs are the child's with the digest of the claims left. -/
def closingProgOf (fixed : Option Dg) : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let inst : DW := dwAt 6
  let keys ← keysM fixed
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let bound ← constW (BitVec.ofNat 64 actsBound)
  let _ ← itemsM chainId (kidCells * 1) z keys z
  let kc ← constW (BitVec.ofNat 64 (kidCells * 1))
  let kl ← consReadW kc.toConsPtr
  let bd ← consReadW (zero : W .u64).toConsPtr
  let p ← childM bd.1
  let q ← keyM p bd.2 kl.1 kl.2 keys
  let st ← statementM p q
  sameD st.pre pre
  sameD st.inst inst
  requireLtW st.acts bound
  let cc ← constW 1#64
  let cl ← consReadW cc.toConsPtr
  let r ← nextM cl.1 z st.claims z inst keys
  let left ← readD r
  let post ← allocD st.post
  let s12 ← consAllocW st.exits.d zero
  let s11 ← consAllocW st.exits.c s12.fromConsPtr
  let s10 ← consAllocW st.exits.b s11.fromConsPtr
  let s9 ← consAllocW st.exits.a s10.fromConsPtr
  let s8 ← consAllocW st.deposits.d s9.fromConsPtr
  let s7 ← consAllocW st.deposits.c s8.fromConsPtr
  let s6 ← consAllocW st.deposits.b s7.fromConsPtr
  let s5 ← consAllocW st.deposits.a s6.fromConsPtr
  let s4 ← consAllocW left.d s5.fromConsPtr
  let s3 ← consAllocW left.c s4.fromConsPtr
  let s2 ← consAllocW left.b s3.fromConsPtr
  let s1 ← consAllocW left.a s2.fromConsPtr
  let s0 ← consAllocW st.acts s1.fromConsPtr
  let ret ← consAllocW post.fromHashPtr s0.fromConsPtr
  pure ret.fromConsPtr

/-! ## The book -/

def entrySrcOf (fixed : Option Dg) : SemSrc := SemM.regionC entryId "ssq_closing" 1 (carried fixed) (closingProgOf fixed)
def chainSrc : SemSrc := SemM.regionC chainId "ssq_fold_chain" 1 8 (chainProg chainId)
def enteredSrc : SemSrc := SemM.regionC enteredId "ssq_below_entered" 1 5 enteredProg
def exitedSrc : SemSrc := SemM.regionC exitedId "ssq_below_exited" 1 14 exitedProg
def leftSrc : SemSrc := SemM.regionC leftId "ssq_claim_left" 1 20 leftProg
def provedSrc : SemSrc := SemM.regionC provedId "ssq_claim_proved" 1 20 provedProg
def doneSrc : SemSrc := SemM.regionC doneId "ssq_claims_done" 1 20 doneProg
def tradedSrc : SemSrc := SemM.regionC tradedId "ssq_claims_traded" 1 20 tradedProg
def belowSrc : SemSrc := SemM.regionC belowId "ssq_claim_below" 1 20 belowProg
def boundSrc : SemSrc := SemM.regionC boundId "ssq_claim_bound" 1 20 boundProg
def rightsSrc : SemSrc := SemM.regionC rightsId "ssq_claims_rights" 1 20 rightsProg
def executedSrc : SemSrc := SemM.regionC rSbpfEvidence "ssq_claims_executed" 1 20 (sbpfEvidenceProg takenM nextM)
def pairedSrc : SemSrc := SemM.regionC pairedId "ssq_claim_paired" 1 20 pairedProg

/-- The book. With no `fixed` keys their hash is in its statement, as in a fold's, and it can be a child. With them fixed its statement is a batch's, word for word, and it is
no child of anything: Solana checks that one, and a batch whose last claims it takes in needs no root over it. -/
def closingBookOf (fixed : Option Dg) : SemBook :=
  { name := if fixed.isSome then "solana_squared_closing_root" else "solana_squared_closing", hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := TransparentMachine.machineBook.srcs ++ [entrySrcOf fixed, chainSrc, enteredSrc, exitedSrc, leftSrc, provedSrc, doneSrc, tradedSrc, belowSrc, boundSrc, rightsSrc, executedSrc, pairedSrc] }

/-- The book of the closings that other proofs take in. -/
abbrev closingBook : SemBook := closingBookOf none

/-- `ssq-closing-emit <dir>`: `solana_squared_closing`. `ssq-closing-emit <dir> <four words>`: `solana_squared_closing_root`, whose keys hash to the words. -/
def main (args : List String) : IO Unit := do
  let bad {α : Type} : IO α := throw (IO.userError "usage: ssq-closing-emit <dir> [<four words of the keys' hash>]")
  let dir :: keys := args | bad
  match keys.mapM String.toNat? with
  | some [] => writeBook dir "solana_squared_closing" closingBook (foldAbi none)
  | some [a, b, c, d] =>
    let k := some ⟨BitVec.ofNat 64 a, BitVec.ofNat 64 b, BitVec.ofNat 64 c, BitVec.ofNat 64 d⟩
    writeBook dir "solana_squared_closing_root" (closingBookOf k) (foldAbi k)
  | _ => bad

#assert_std_axioms leftProg provedProg boundProg tradedProg rightsProg pairedProg doneProg enteredProg exitedProg belowProg closingProgOf closingBookOf main

end PanZk.Zkvm.SolanaSquared.Closing
