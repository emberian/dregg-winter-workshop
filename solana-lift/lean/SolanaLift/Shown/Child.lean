-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.Message

/-!
# A leg of a child ledger's account

`CLAIMS_CHILD` (`dsig_solana_wire::claim_run::child`, Lean `ChildSettles`). A child is an account of its parent whose commitment is the child's root, and a batch of it is a leg of that account. The leg is
established from a check that came to its end of a proof of the child's own batch. What the check has not in it, who the parent's transaction is with, which entries came down and which exits go up, is told in
the memory of the account of claims, and its digests are compared with those of the check's statement.

What the child's batch leaves to be claimed, legs of children of its own among it, is established before this in another account of claims, opened for the child's name in place of a vault's address, and given
here beside the check. So one instruction serves every depth.
-/

namespace SolanaLift.Shown.Child
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

/-! ## What is told: offsets of its fields, and its lists -/

def nNumber := 32
def nNonce := 40
def nSlot := 48
def nBook := 56
def bookLen := 48
def nCounts := 104
def nLists := 108
/-- Bytes of an entry or an exit: to whom, lamports, the data. -/
def toldLen := 72
def mostKeys := 8
def mostTouched := 16
def mostCrossings := 32

def zT := g + 256
def zLen := g + 264
def zKeys := g + 272
def zTouched := g + 280
def zDown := g + 288
def zUp := g + 296
def zEnd := g + 304
def zI := g + 312
def zN := g + 320
/-- Lamports that came down and that went up: the sum's low word, and how often it went past the last. -/
def zCame := g + 328
def zLeft := g + 344
def zIs := g + 360
def zTo := g + 368
/-- The child's name, padded to 50 bytes; what it calls itself. -/
def zName := g + 384
def zInst := g + 440
/-- The digests of the entries, of the exits, and of the exits that go on up. -/
def zDowns := g + 480
def zUps := g + 512
def zOwed := g + 544
/-- The front of the leg, as `legBlocks` reads it: the transaction, the account, its commitment after, what it moves. -/
def zLeg := g + 576

def told : E := at_ zT
def many (i : Nat) : E := w1 told (nCounts + i)

/-- `s` for each of the pieces of `n` bytes from `a` up to `b`, which `zI` goes through. -/
def eachOf (a b : E) (n : Nat) (s : Stm) : Stm := put zI a ++ .unless (eq (at_ zI) b) (.loop (s ++ put zI (at_ zI + lit n)) (ne (at_ zI) b))

/-- The digest of the crossings between the two places, as a batch's statement has it, and their lamports. -/
def crossings (kind : Nat) (a b : E) (d sum : Nat) : Stm :=
  let n : E := w8 (at_ zI) 32
  .all [
    zero 32 (lit d), put sum 0, put (sum + 8) 0,
    eachOf a b toldLen <| .all [
      must 900 (lt n (.lit 0x4000000000000000)), comp (lit d) (lit d) (at_ zI), comp (lit d) (lit d) (at_ zI) 0 0 40, words4 (lit kind) n 0 0, comp (lit d) (lit d) (lit gBlock),
      put sum (at_ sum + n), .unless (.mk .ge (at_ sum) n) <| put (sum + 8) (at_ (sum + 8) + 1)]]

/-- `zIs := ` whether the key at `k` is among the accounts of the transaction. -/
def touches (k : E) : Stm := .all [put zIs 0, put zTo (at_ zTouched), .loop (.all [
  .unless (ne (keyDiff (at_ zTo) k) 0) <| put zIs 1, put zTo (at_ zTo + 32)]) (ne (at_ zTo) (at_ zDown))]

/-- The words of the data that is `LANDING`: an exit for an account of the ledger above. -/
def lands (x : E) : E := .bin .or (.bin .xor (w8 x 40) 17) (.bin .or (w8 x 48) (.bin .or (w8 x 56) (w8 x 64)))

/-- Data: how many bytes of the memory tell of the leg. Accounts: payer (signer), claims, the check of the child's batch, and where that batch leaves claims, the account in which they were established. -/
def show_ : Stm :=
  let below : E := acct 3
  let st (j : Nat) : E := check + lit (Settle.bw j)
  .all [
    need 901 [eq (at_ countAt) 3, eq (at_ countAt) 4], must 902 (eq ixl 5), opened, idle, finished,
    .unless (eq (at_ countAt) 3) <| .all [owned 903 below, must 903 (ne below claims), must 904 (.mk .ge (w8 below aLen) (lit headLen))],
    -- The lists, one after another, to the end of what is told.
    put zT mem, put zLen (w4 ixd 1), must 905 (le (at_ zLen) memLen), must 906 (le (lit nLists) (at_ zLen)), must 906 (le 1 (many 0)), must 906 (le (many 0) (lit mostKeys)), must 906 (le 1 (many 1)),
    must 906 (le (many 1) (lit mostTouched)), must 906 (le (many 2 + many 3) (lit mostCrossings)),
    put zKeys (told + lit nLists), put zTouched (at_ zKeys + many 0 * 32), put zDown (at_ zTouched + many 1 * 32), put zUp (at_ zDown + many 2 * lit toldLen), put zEnd (at_ zUp + many 3 * lit toldLen),
    must 906 (eq (at_ zEnd) (told + at_ zLen)),
    -- The check is under one of the keys that the account's own key names.
    put zIs 0, eachOf (at_ zKeys) (at_ zTouched) 32 <| .unless (ne (keyDiff (at_ zI) check 0 (Settle.cw Settle.kKey)) 0) <| put zIs 1, must 907 (eq (at_ zIs) 1),
    -- It is of the child of this ledger at that address.
    chain0, link_ (hp hInst), link_ told, linkW 13 0 0 0, copy 32 (lit zName) (lit gChain), zero 18 (lit zName) 32,
    framedTo (lit zInst) "solana-squared.step-instance/v1" [(lit zName, 50), (told + lit nBook, lit bookLen)], same 908 32 (lit zInst) check 0 (Settle.bw Settle.bInstance),
    -- What it leaves is established.
    .unless (eq (keyDiff (st Settle.bClaims) (lit gZero)) 0) <| .all [
      must 909 (eq (at_ countAt) 4), must 910 (eq (w8 below aData) (.lit tag)), must 910 (eq (w8 below (hw hPhase)) (lit pIdle)), must 910 (ne (w8 below (hw hCount)) 0),
      same 911 32 below (lit zName) (hw hVault) 0, same 911 32 below (lit zInst) (hw hInst) 0, same 911 32 below check (hw hClaims) (Settle.bw Settle.bClaims)],
    -- What it took in and paid.
    crossings 1 (at_ zDown) (at_ zUp) zDowns zCame, same 912 32 (lit zDowns) check 0 (Settle.bw Settle.bDigests),
    crossings 2 (at_ zUp) (at_ zEnd) zUps zLeft, same 912 32 (lit zUps) check 0 (Settle.bw (Settle.bDigests + 4)),
    -- What the leg moves is that many lamports, or as many fewer than none. The upper words differ by what the lower ones borrow, and by one more where it is less than none.
    put zN (at_ zCame - at_ zLeft), .unless (.mk .ge (at_ zCame) (at_ zLeft)) <| put (zCame + 8) (at_ (zCame + 8) - 1), put (zCame + 8) (at_ (zCame + 8) - at_ (zLeft + 8)),
    need 913 [eq (at_ (zCame + 8)) 0, eq (at_ (zCame + 8)) (.lit maxWord)],
    .unless (ne (at_ (zCame + 8)) 0) <| must 913 (lt (at_ zN) (.lit 0x4000000000000000)), .unless (eq (at_ (zCame + 8)) 0) <| must 913 (lt (.lit 0xC000000000000000) (at_ zN)),
    -- To whom, and by which transaction: the exits from the last to the first.
    touches told, must 914 (eq (at_ zIs) 1),
    zero 32 (lit zOwed), put zI (at_ zEnd),
    .unless (eq (at_ zI) (at_ zUp)) <| .loop (.all [
      put zI (at_ zI - lit toldLen),
      .ite (eq (lands (at_ zI)) 0)
        (.all [must 915 (eq (many 1) 2), must 915 (ne (keyDiff (at_ zI) told) 0), touches (at_ zI), must 915 (eq (at_ zIs) 1)])
        (.all [words4 8 (w8 (at_ zI) 32) 0 0, comp (lit zOwed) (lit gBlock) (lit zOwed), comp (lit zOwed) (at_ zI) (lit zOwed) 0 40, comp (lit zOwed) (at_ zI) (lit zOwed)])]) (ne (at_ zI) (at_ zUp)),
    chain0, link_ (lit zDowns), link_ (lit zUps), linkW 16 (w8 told nNumber) 0 0, comp (lit gChain) (lit gChain) (lit zOwed), comp (lit zLeg) (lit gZero) (lit gChain),
    eachOf (at_ zTouched) (at_ zDown) 32 <| comp (lit zLeg) (lit zLeg) (at_ zI),
    copy 32 (lit zLeg) told 32, copy 32 (lit zLeg) (st Settle.bPost) 64, put (zLeg + 96) (at_ zN), put (zLeg + 104) 0, put (zLeg + 112) 0,
    framedTo (lit gVk) "solana-squared.vk.child/v1" [(told + lit nBook, lit bookLen), (at_ zKeys, at_ zTouched - at_ zKeys)],
    legBlocks (lit zLeg) (lit (zLeg + 64)) (st Settle.bPre) (lit gVk) (w8 told nNonce) (w8 told nSlot), foreign, holds]

end SolanaLift.Shown.Child
