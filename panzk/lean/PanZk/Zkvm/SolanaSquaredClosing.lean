-- SPDX-License-Identifier: AGPL-3.0-or-later
import PanZk.Zkvm.SolanaSquaredFold

/-!
# A batch and the proofs of what it claims, as one proof

A batch's proof names by one digest what it leaves to be shown. A claim that an account's key takes a leg may itself be shown by a proof: of a
market's run of orders, say. The book here verifies the proof of a batch, or of a fold of batches, and beside it the proofs of its claims, and
states the same span with the claims that are left: with none, it is a proof of a batch without claims, and whoever checks it holds nothing else.

It is made of the fold's parts (`SolanaSquaredFold`): the one verifier of every shape, the keys that name the batches' shapes, and the
statement of a span. New are the lanes of the claims, one a claim, in the batch's order. A lane hashes its claim into a chain from
zero, which has to end in the batch's digest, and either leaves the claim, hashing it into the chain of those left, or shows it (`provedProg`), or shows a
market's leg with the legs of the orders it filled (`tradedProg`).

**A key that is a program** (`provenKey`) names what may be a proof under it: the hash of a list of descriptors' names, each of proofs of one
program in one room; four words of terms; and the asset of its second port. A proof of one of those shapes takes the account's leg
when its statement is of a run from the commitment before to the commitment after, on the terms, whose outputs after the first are what the
account gained in lamports and in the asset. That is the statement of a venue's book (`ProofFission`). The key names shapes and no
program of this book, so a new program needs no new book here, and nobody's leave.

**Orders.** Who trades with a market signs an order and not its leg (`SolanaSquaredBook/SignedOrders`): what it is paid is known when the batch is made. A proof
of that book shows the legs of all orders of one transaction on one market, and its outputs name them with what each was paid. The lane takes it with the
market's leg after them, when the market's proof has the same orders with the same payments as its first and last output, in the same transaction and of the
same asset. The shapes of the proofs of that book are in this book's keys: a batch's owners are safe only if whoever checks this knows them.

**What is hidden from whom.** The proofs that are verified here hide nothing: whoever makes this proof is given a leg's whole proof, and learns what
its maker does not hide by other means. Whoever receives a hiding proof of this run learns its statement.
-/

namespace PanZk.Zkvm.SolanaSquared.Closing

open PanZk.Zkvm.SemVmRegionsEmit
open PanZk.Zkvm.SemDsl
open PanZk.Zkvm.SemVmState
open PanZk.Zkvm.SolanaSquared.Book (Word Dg DW readD allocD sameD hashD chainM dwAt keyDepth)
open PanZk.Zkvm.SolanaSquared.Fold

set_option autoImplicit false

/-! ## The regions' numbers: after the verifier's nine -/

def entryId : Nat := 9
def chainId : Nat := 10
def leftId : Nat := 11
def provedId : Nat := 12
def doneId : Nat := 13
def tradedId : Nat := 14

/-! ## The lanes of claims -/

/-- Call the lane of the next claim, whose number is the first word of cell `p`; its record starts two cells on. Carried are the chain of the
claims so far, where it has to end, the chain of those left, the instance, and the hash of the names of the orders' proofs. -/
def nextM (p : W .u64) (acc target left inst signers : DW) : SemM (W .u64) := do
  let t ← consReadW p.toConsPtr
  let b ← constW (BitVec.ofNat 64 chainId)
  requireLtW b t.1
  let q ← addKW p 2#64
  callW t.1 q q (acc.wires ++ target.wires ++ left.wires ++ inst.wires ++ signers.wires)

/-- `11`: a claim that is left. At `p`: its digest. -/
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
  out : W .u64

/-- A leg that a proof shows. At `p`: the transaction, the account, the commitment after, `(lamports, asset)`, `(amount, _)`, the commitment before, `(count, slot)`, a cell that is not
read; the hash of the key's names, its terms; and the proof (`takenM`). The proof is of one of the key's shapes, from the one commitment to the other, on the
terms, and says what the account gained. -/
def legM (p : W .u64) (inst : DW) : SemM LegW := do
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
  let head ← constW 18#64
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
  pure ⟨y, tx, key, a, o⟩

/-- `12`: a leg that a proof shows (`legM`). -/
def provedProg : SemM (W .u64) := do
  let p ← arg0W
  let l ← legM p (dwAt 14)
  let acc ← hashD (dwAt 2) l.y
  let q ← addKW p 18#64
  nextM q acc (dwAt 6) (dwAt 10) (dwAt 14) (dwAt 18)

/-- `14`: orders on a market, and the market's leg, which is the claim after theirs. At `p`: the proof of the orders' legs (`takenM`), and the market's leg (`legM`). The first proof goes
from the chain of claims so far to the one with the orders' legs, for this instance. The two proofs have as many orders, of one digest, and the first says that they are of the
leg's transaction, account and asset. -/
def tradedProg : SemM (W .u64) := do
  let p ← arg0W
  let zero ← constW 0#64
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
  let l ← legM p₁ (dwAt 14)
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

/-- `13`: every claim had its lane. The result is a pointer to the digest of those left. -/
def doneProg : SemM (W .u64) := do
  sameD (dwAt 2) (dwAt 6)
  let l ← allocD (dwAt 10)
  pure l.fromHashPtr

/-! ## The entry -/

/-- The entry: carried are the root before, the instance and the hash of the keys unless it is `fixed`. The heap starts as that of a fold of one child
does, with cell `1` for where the claims' records are, cell `6` for the hash of the names of the orders' proofs and cell `8` for that of the batches', which make the keys' hash. The outputs are the child's with the digest of the claims left. -/
def closingProg (fixed : Option Dg) : SemM (W .u64) := do
  let pre : DW := dwAt 2
  let inst : DW := dwAt 6
  let keys ← keysM fixed
  let zero ← constW 0#64
  let z : DW := ⟨zero, zero, zero, zero⟩
  let bound ← constW (BitVec.ofNat 64 actsBound)
  let six ← constW 6#64
  let signers ← readD six
  let eight ← constW 8#64
  let batches ← readD eight
  let both ← chainM z [batches, signers]
  sameD both keys
  let _ ← itemsM chainId (kidCells * 1) z batches z
  let kc ← constW (BitVec.ofNat 64 (kidCells * 1))
  let kl ← consReadW kc.toConsPtr
  let bd ← consReadW (zero : W .u64).toConsPtr
  let p ← childM bd.1
  let q ← keyM p bd.2 kl.1 kl.2 batches
  let st ← statementM p q
  sameD st.pre pre
  sameD st.inst inst
  requireLtW st.acts bound
  let cc ← constW 1#64
  let cl ← consReadW cc.toConsPtr
  let r ← nextM cl.1 z st.claims z inst signers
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

def entrySrc (fixed : Option Dg) : SemSrc := SemM.regionC entryId "ssq_closing" 1 (carried fixed) (closingProg fixed)
def chainSrc : SemSrc := SemM.regionC chainId "ssq_fold_chain" 1 8 (chainProg chainId)
def leftSrc : SemSrc := SemM.regionC leftId "ssq_claim_left" 1 20 leftProg
def provedSrc : SemSrc := SemM.regionC provedId "ssq_claim_proved" 1 20 provedProg
def doneSrc : SemSrc := SemM.regionC doneId "ssq_claims_done" 1 20 doneProg
def tradedSrc : SemSrc := SemM.regionC tradedId "ssq_claims_traded" 1 20 tradedProg

/-- The book. With no `fixed` keys their hash is in its statement; with keys fixed the statement is a span's, word for word. -/
def closingBook (fixed : Option Dg) : SemBook :=
  { name := if fixed.isSome then "solana_squared_closing_root" else "solana_squared_closing", hashKind := .turboShake12, rootMode := .arenaHashPtr,
    srcs := TransparentMachine.machineBook.srcs ++ [entrySrc fixed, chainSrc, leftSrc, provedSrc, doneSrc, tradedSrc] }

/-- `ssq-closing-emit <dir>`: `solana_squared_closing`. `ssq-closing-emit <dir> <four words>`: `solana_squared_closing_root`, whose keys hash to the
words. -/
def main (args : List String) : IO Unit := do
  let bad {α : Type} : IO α := throw (IO.userError "usage: ssq-closing-emit <dir> [<four words of the keys' hash>]")
  let dir :: keys := args | bad
  match keys.mapM String.toNat? with
  | some [] => writeBook dir "solana_squared_closing" (closingBook none) (foldAbi none)
  | some [a, b, c, d] =>
    let k := some ⟨BitVec.ofNat 64 a, BitVec.ofNat 64 b, BitVec.ofNat 64 c, BitVec.ofNat 64 d⟩
    writeBook dir "solana_squared_closing_root" (closingBook k) (foldAbi k)
  | _ => bad

#assert_std_axioms leftProg provedProg tradedProg doneProg closingProg closingBook main

end PanZk.Zkvm.SolanaSquared.Closing
