-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Life

/-!
# A batch settles

`Acts.settle` of `PanZk.Zkvm.SolanaSquaredBook.Boundary`, by the check of a last proof. The program of `SolanaLift.LastProof` says in an account of its own what it checked; `take` makes a check
of that (`dsig_solana_wire::semvm::last_proof`), `flows` is told what the batch took in and paid, whose digests the statement has, `checkSettle` finds that all is told and that the vault names the
key (`dsig_solana_wire::semvm::settle`), and `settle` compares the check with the batch's header and the vault.

Batches after one another settle at once by one check of all of them. What is certified is the last one's header, which names those before it by their trail (`trailOf`): the settlement brings their
digests, each goes to its place in the vault's history, and what all of them pay is the check's to say, in one record at the number of the first.

A check may leave claims, as one of a batch does that gives a message back. They are shown in an account of claims (`dsig_solana_wire::claim_run::Head`) of this program: what is in one was left there by a
run of an instruction of `SolanaLift.Shown`, at each moment of the program's life (`ProgramWorld.claims_are_of_runs`). A check that comes with a run of the ledger in its place is refused.
-/

namespace SolanaLift.Vault.Settle
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Crossing Life SealedQueue

set_option autoImplicit false

def opSettle := 34
def opCheckClose := 48
def opFlows := 49
def opCheckSettle := 50
def opTakeCheck := 100

/-! ## A check's account, in words -/

/-- The tag and the words before the statement (`machine::CHECK_MAGIC`, `machine::c::LEN`). -/
def checkTag : UInt64 := word "SSQCHK04"
def headWords := 40
def kPayer := 1
def kKey := 5
def kPhase := 9
def kDone := 6
def kSettled := 7
/-- Word `i` of the check, and word `j` of its batch: the statement's 32, then what is told of it. -/
def cw (i : Nat) : Nat := aData + 8 * i
def bw (j : Nat) : Nat := cw (headWords + j)
def statementLen := 32
/-- Words of a check that `take` makes. -/
def checkWords := headWords + statementLen + 62

def bPre := 4
def bPost := 11
def bInstance := 15
def bActs := 19
def bClaims := 20
/-- Active stake-roster / `QAxCert` root slot (`words[20..24)` of the 32-word `RootPublicFrame`, replacing the L1 claims crank in `vault_node.so`). -/
def bRosterOrQax := 20
/-- The digests of the entries (`inputs_chain`) and of the exits (`exits_root`). -/
def bDigests := 24
def bVault := 32
def bSeq := 36
def bInbox := 37
def bChain := 38
def bTold := 42
def bCount := 50
def bTotal := 51
def bFrontier := 52
def bBegun := 88
def bOwes := 89
def bLast := 90
def bEntries := 91

def yPayer := own + 1408
def yVault := own + 1416
def yCheck := own + 1424
def yI := own + 1432
def yAt := own + 1440
def yLeft := own + 1448
def yKind := own + 1456
def yFound := own + 1464
def yNode := own + 1472
def yBlock := own + 1504
def yTo := own + 1536
def yZero := own + 1600

def check := at_ yCheck

/-- The check of the one who signs: it was opened by it. -/
def opened : Stm := .all [
  owned 400 check, signer 401 (at_ yPayer), must 402 (.mk .ge (w8 check aLen) (lit (8 * headWords))), must 403 (eq (w8 check (cw 0)) (.lit checkTag)), same 404 32 check (at_ yPayer) (cw kPayer) aKey]
/-- It has a batch's words. -/
def ofBatch : Stm := must 405 (.mk .ge (w8 check aLen) (lit (8 * checkWords)))

/-! ## From the other program's account to a check -/

/-- Accounts: who opened the other program's account (signer), that account, the check's account, new and zero. The key is of the program, the circuit's name, and the words of the statement
that no proof may choose. -/
def take : Stm :=
  let s := acct 1
  .all [
    must 410 (eq (at_ countAt) 3), must 411 (eq ixl 1), put yCheck (acct 2), signer 412 (acct 0), owned 413 check, must 414 (.mk .ge (w8 s aLen) 448),
    -- All its calls have run, and who sends this opened it.
    must 415 (eq (w8 s aData) 2), same 416 32 s (acct 0) (aData + 104) aKey, allZero 417 56 s (aData + 136 + 8 * statementLen),
    must 418 (eq (.bin .rsh (w8 check aLen) 3) (lit checkWords)), put yI 0,
    .loop (must 419 (eq (w8 (check + at_ yI) aData) 0) ++ put yI (at_ yI + 8)) (lt (at_ yI) (lit (8 * checkWords))),
    copy 32 (lit yBlock) s 0 (aData + 136), put (yBlock + 32) (w8 s (aData + 136 + 80)), putName 0 "SSQLAST1",
    hash (lit yNode) [(lit (nameAt 0), 8), (s + lit aOwner, 32), (s + lit (aData + 8), 32), (lit yBlock, 40)],
    .st .b8 check (cw 0) (.lit checkTag), copy 32 check (acct 0) (cw kPayer) aKey, copy 32 check (lit yNode) (cw kKey), .st .b8 check (cw kPhase) (lit kDone),
    copy (8 * statementLen) check s (bw 0) (aData + 136)]

/-! ## What it took in and paid -/

def flowLen := 80

/-- One more entry or exit, at `yAt`: to whom, lamports, the kind, the data. -/
def flow : Stm :=
  let f := at_ yAt
  let b (j : Nat) : E := w8 check (bw j)
  let ptr (j : Nat) : E := check + lit (bw j)
  let told : E := ptr bTold + .bin .lsh (at_ yKind - 1) 5
  let front (e : E) : E := ptr bFrontier + .bin .lsh e 5
  .all [
    must 420 (lt (w8 f 32) (.lit limit)),
    -- The ledger's chain of them.
    compress fPermute (lit yNode) told f, compress fPermute (lit yNode) (lit yNode) f 0 0 48,
    put yBlock (at_ yKind), put (yBlock + 8) (w8 f 32), put (yBlock + 16) (w8 f 40), put (yBlock + 24) 0, compress fPermute told (lit yNode) (lit yBlock),
    .unless (ne (at_ yKind) 1) <| .all [
      -- The vault's chain.
      copy 32 (lit yTo) f, zero 18 (lit yTo) 32, link (ptr bChain) (ptr bChain) (ptr bInbox) (f + 32) (lit yTo) (f + 40) (f + 48),
      .st .b8 check (bw bInbox) (b bInbox + 1), .st .b8 check (bw bLast) (w8 f 40),
      -- The actions that it comes to: a call is run as well.
      put yFound 1, .unless (ne (w8 f 40) (lit kCall)) <| put yFound 2, addTo yFound (b bOwes), .st .b8 check (bw bOwes) (at_ yFound)],
    .unless (ne (at_ yKind) 2) <| .all [
      -- One that gives an entry back is told right after it.
      .unless (ne (w8 f 40) (lit kBack)) <| .all [
        put yFound (.lit 0xffffffffffffffff),
        .unless (ne (.bin .or (.bin .xor (w8 f 48) (b bInbox - 1)) (.bin .or (w8 f 56) (.bin .or (w8 f 64) (w8 f 72)))) 0) <| .unless (eq (b bOwes) (.lit 0xffffffffffffffff)) <|
          .all [put yFound (b bOwes), .unless (ne (b bLast) (lit kCall)) <| put yFound (b bOwes - 1)],
        .st .b8 check (bw bOwes) (at_ yFound)],
      must 421 (lt (b bCount) 256), putName 1 "SSQEXIT2",
      hash (lit yNode) [(lit (nameAt 1), 8), (ptr bVault, 32), (ptr bSeq, 8), (ptr bCount, 4), (f, 32), (f + 32, 8), (f + 40, 8), (f + 48, 32)],
      -- It ends every full subtree whose size divides the new count.
      put yI 0, put yFound (b bCount + 1), putName 1 "SSQENOD1",
      .unless (eq (.bin .and (at_ yFound) 1) 1) <| .loop (.all [
          slicesOf [(lit (nameAt 1), 8), (front (at_ yI), 32), (lit yNode, 32)], .sys sysKeccak [lit slices, 3, lit yNode],
          put yI (at_ yI + 1), put yFound (.bin .rsh (at_ yFound) 1)]) (eq (.bin .and (at_ yFound) 1) 0),
      -- One of the nine that there are.
      must 423 (le (at_ yI) 8), copy 32 (front (at_ yI)) (lit yNode), .st .b8 check (bw bCount) (b bCount + 1),
      must 422 (le (w8 f 32) (.lit 0xffffffffffffffff - b bTotal)), .st .b8 check (bw bTotal) (b bTotal + w8 f 32)],
    put yAt (at_ yAt + lit flowLen), put yLeft (at_ yLeft - lit flowLen)]

/-- Data: 1 for entries the batch took in or 2 for exits it paid, then the next of them. Accounts: payer (signer), vault, check. The first of these calls fixes which batch of the vault it is. -/
def flows : Stm := .all [
  must 430 (eq (at_ countAt) 3), must 431 (le 2 ixl), put yPayer (acct 0), put yVault (acct 1), put yCheck (acct 2), isVault (at_ yVault), opened, ofBatch,
  must 432 (eq (w8 check (cw kPhase)) (lit kDone)),
  .unless (ne (w8 check (bw bBegun)) 0) <| .all [
    copy 32 check (at_ yVault) (bw bVault) aKey, .st .b8 check (bw bSeq) (field (at_ yVault) vSeq), .st .b8 check (bw bInbox) (field (at_ yVault) vInbox),
    copy 32 check (at_ yVault) (bw bChain) (aData + vInboxChain), .st .b8 check (bw bBegun) 1],
  must 433 (eq (w8 check (bw bBegun)) 1), same 434 32 check (at_ yVault) (bw bVault) aKey,
  put yKind (w1 ixd 1), must 435 (ne (at_ yKind) 0), must 435 (le (at_ yKind) 2), put yAt (ixd + 2), put yLeft (ixl - 2),
  .unless (eq (at_ yLeft) 0) <| .loop (must 436 (le (lit flowLen) (at_ yLeft)) ++ flow) (ne (at_ yLeft) 0)]

/-! An account of claims, in words: its tag, then of which vault and ledger they are, the digest of them, how many, whether one is under way, and how many are not of the queue's calls alone. -/
def claimsTag : UInt64 := word "SSQCLM02"
def mw (i : Nat) : Nat := aData + 8 * i
def mVault := 5
def mInstance := 9
def mClaims := 13
def mCount := 17
def mPhase := 18
def mForeign := 19

/-- Some of the digests in the data are the check's key: `yFound` says so. `yLeft` has their length. -/
def amongKeys : Stm := .all [
  put yFound 0, put yI 0,
  .loop (
    let d (i : Nat) : E := .bin .xor (w8 (ixd + at_ yI) (1 + 8 * i)) (w8 check (cw kKey + 8 * i))
    .all [.unless (ne (.bin .or (.bin .or (d 0) (d 1)) (.bin .or (d 2) (d 3))) 0) <| put yFound 1, put yI (at_ yI + 32)]) (lt (at_ yI) (at_ yLeft))]

/-- All is told, the claims it leaves are shown, and the vault settles by the check's key. Data: the digests of the keys the vault settles by.
Accounts: payer (signer), vault, check, and where it leaves claims the account that has them shown, whoever's it is. -/
def checkSettle : Stm :=
  let b (j : Nat) : E := w8 check (bw j)
  let shown : E := acct 3
  .all [
    need 440 [eq (at_ countAt) 3, eq (at_ countAt) 4], put yPayer (acct 0), put yVault (acct 1), put yCheck (acct 2), isVault (at_ yVault), opened, ofBatch, must 441 (eq (w8 check (cw kPhase)) (lit kDone)),
    same 442 32 check (at_ yVault) (bw bVault) aKey, must 443 (eq (b bBegun) 1), same 444 64 check check (bw bTold) (bw bDigests),
    -- One of the keys, at most sixteen of them.
    put yLeft (ixl - 1), must 446 (le (at_ yLeft) (lit (32 * 16))), must 446 (eq (.bin .and (at_ yLeft) 31) 0), must 447 (ne (at_ yLeft) 0),
    amongKeys, must 447 (eq (at_ yFound) 1),
    putName 0 "SSQKEYS1", hash (lit yNode) [(lit (nameAt 0), 8), (check + lit (bw bInstance), 32), (ixd + 1, at_ yLeft)], same 448 32 (lit yNode) (at_ yVault) 0 (aData + vExecution),
    -- The claims, if there are any; `yKind` is how many of them somebody chose.
    put yKind 0,
    .unless (eq (.bin .or (.bin .or (b bClaims) (b (bClaims + 1))) (.bin .or (b (bClaims + 2)) (b (bClaims + 3)))) 0) <| .all [
      must 445 (eq (at_ countAt) 4), owned 454 shown, must 452 (.mk .ge (w8 shown aLen) (lit (8 * (mForeign + 1)))), must 453 (eq (w8 shown (mw 0)) (.lit claimsTag)),
      must 455 (eq (w8 shown (mw mPhase)) 0), must 456 (ne (w8 shown (mw mCount)) 0), same 457 32 shown check (mw mVault) (bw bVault), same 458 32 shown check (mw mInstance) (bw bInstance),
      same 459 32 shown check (mw mClaims) (bw bClaims), put yKind (w8 shown (mw mForeign))],
    -- Of entries of the queue alone, one at least: it has as many actions as they come to.
    put yFound 0, .unless (eq (b bOwes) 0) <| .unless (ne (b bOwes) (b bActs)) <| .unless (ne (at_ yKind) 0) <| put yFound 1,
    .st .b8 check (bw bEntries) (at_ yFound), .st .b8 check (cw kPhase) (lit kSettled)]

/-- Accounts: payer (signer), check. -/
def checkClose : Stm := .all [must 450 (eq (at_ countAt) 2), must 451 (eq ixl 1), put yPayer (acct 0), put yCheck (acct 1), opened, close check (at_ yPayer)]

/-! ## The chain's tip

`dsig_solana_wire::samasika::Tip::span` (Lean `Samasika.Checkpoint.span_exact`): whether some blocks lead from one tip to another, and what is left of the least density of a window. -/

/-- The two tips, the least density so far and after. -/
def tOld := own + 1664
def tNew := own + 1672
def tLeast := own + 1680
def tFrom := own + 1688
def tTo := own + 1696
def tOn := own + 1704
def tI := own + 1712
def tBlocks := own + 1720
def tWas := own + 1728
def tRoom := own + 1736
def tFirst := own + 1744
def tPast := own + 1752
def tEnd := own + 1760
def tJ := own + 1768
def tSum := own + 1776
def tD := own + 1784

/-- `v` where it is less than what is at `x`; or where it is more. -/
def least_ (x : Nat) (v : E) : Stm := .unless (le (at_ x) v) (put x v)
def most (x : Nat) (v : E) : Stm := .unless (le v (at_ x)) (put x v)

def spanF : Stm :=
  let count (t : Nat) (i : E) : E := w2 (at_ t + .bin .lsh i 1) 16
  let i := at_ tI
  let e := at_ tFirst
  .all [
    must 460 (lt (w8 (at_ tNew) 8) (.lit limit)), must 460 (lt (w8 (at_ tOld) 8) (.lit limit)),
    put tFrom (.bin .rsh (w8 (at_ tOld) 8) 14), put tTo (.bin .rsh (w8 (at_ tNew) 8) 14), must 461 (le (at_ tFrom) (at_ tTo)), put tOn (at_ tTo - at_ tFrom),
    put tBlocks 0, put tI 0,
    .loop (.all [
        -- The blocks in sub-window `to - i` beyond those that were there, and the slots after the old tip and up to the new one that it has.
        put tWas 0, .unless (lt i (at_ tOn)) <| put tWas (count tOld (i - at_ tOn)),
        must 462 (le (at_ tWas) (count tNew i)), put tWas (count tNew i - at_ tWas),
        put tRoom 0, .unless (lt (at_ tTo) i) <| .all [
          put tFirst (.bin .lsh (at_ tTo - i) 14), put tPast (at_ tFirst + 16384), least_ tPast (w8 (at_ tNew) 8 + 1), most tFirst (w8 (at_ tOld) 8 + 1),
          .unless (le (at_ tPast) (at_ tFirst)) <| put tRoom (at_ tPast - at_ tFirst)],
        must 463 (le (at_ tWas) (at_ tRoom)), need 464 [ne i 0, ne (at_ tWas) 0], put tBlocks (at_ tBlocks + at_ tWas), put tI (i + 1)]) (lt i 11),
    must 465 (le (at_ tBlocks) (w8 (at_ tNew))), must 465 (eq (w8 (at_ tNew) - at_ tBlocks) (w8 (at_ tOld))),
    -- The windows that were over on the way and are measured.
    put tFirst 1, .unless (le 30 (at_ tFrom)) <| put tFirst (31 - at_ tFrom), put tEnd (at_ tFirst + 22), least_ tEnd (at_ tOn),
    .unless (lt (at_ tEnd) e) <| .loop (.all [
        put tSum 0, put tJ 0,
        .loop (.all [
            -- How far the sub-window lies before the new tip's, and before the old one's.
            put tD (at_ tOn + 10 - e - at_ tJ),
            .unless (le 11 (at_ tD)) <| put tSum (at_ tSum + count tNew (at_ tD)),
            .unless (lt (at_ tD) 11) <| .unless (lt 10 (e + at_ tJ)) <| put tSum (at_ tSum + count tOld (10 - e - at_ tJ)),
            put tJ (at_ tJ + 1)]) (lt (at_ tJ) 10),
        least_ tLeast (at_ tSum), put tFirst (e + 1)]) (le e (at_ tEnd))]

/-! ## The settlement -/

def hInstance := 1
def hEpoch := 33
def hSeq := 41
def hPre := 49
def hPost := 99
def hZoda := 149
def hInbox := 293
def hChain := 301
def hExits := 333
def hTotal := 365
def hTip := 373
/-- Every batch before this one, as the vault has all that it settled (`dsig_solana_wire::bridge_vault::trail`). -/
def hTrail := 411
def headerLen := 442
/-- It is the header's last field, and the header comes after the instruction's number. -/
example : hTip + 38 = hTrail ∧ hTrail + 32 = 1 + headerLen := by decide
/-- Batches that one settlement takes, at most. -/
def mostAtOnce := 64

def zSettler := own + 1808
def zBatch := own + 1816
def zDigest := own + 1824
def zSum := own + 1856
def zSum2 := own + 1864
def zUntil := own + 1872
def zNow := own + 1880
def zRoot := own + 1888
def zNul := own + 1920
/-- Who sends this, and the new record. -/
def zProver := own + 1952
def zRecord := own + 1960
/-- How many batches there are before the header's that have not settled, and the length of the data without their digests, which come last. -/
def zMany := own + 1968
def zLong := own + 1976
/-- The lamports of the exits that are paid; their root is at `zRoot`. -/
def zTotal := own + 1984
/-- Where in the history the next digest goes. -/
def zAt := own + 1992
/-- The name of all batches up to one. -/
def zTrail := own + 2000

/-- Where the vault has the digest of the batch with this number, one of the last 256: the place less an account's header. -/
def placeOf (number : E) : E := vault + lit (vEntries + 1) + .bin .lsh (.bin .and number 255) 5
/-- Digest number `i` of those that the settlement brings. -/
def broughtAt (i : E) : E := ixd + at_ zLong + .bin .lsh i 5

/-- The root over the exits told, of which `yI` levels are done: `zRoot` is of the subtree that has the next exit, `zNul` of one of zeros. -/
def exitsRoot : Stm :=
  let front (e : E) : E := check + lit (bw bFrontier) + .bin .lsh e 5
  let node (a b out : E) : Stm := slicesOf [(lit (nameAt 1), 8), (a, 32), (b, 32)] ++ .sys sysKeccak [lit slices, 3, out]
  .all [
    zero 32 (lit zRoot), zero 32 (lit zNul), putName 1 "SSQENOD1", put yI 0, put yLeft (w8 check (bw bCount)),
    .unless (ne (at_ yLeft) 256) <| copy 32 (lit zRoot) check 0 (bw (bFrontier + 32)),
    .unless (eq (at_ yLeft) 256) <| .loop (.all [
        put yFound (.bin .and (at_ yLeft) 1),
        .unless (ne (at_ yFound) 1) <| node (front (at_ yI)) (lit zRoot) (lit zRoot),
        .unless (ne (at_ yFound) 0) <| node (lit zRoot) (lit zNul) (lit zRoot),
        node (lit zNul) (lit zNul) (lit zNul), put yLeft (.bin .rsh (at_ yLeft) 1), put yI (at_ yI + 1)]) (lt (at_ yI) 8)]

/-- The header's own word on what it pays: its total and its root are those that are paid. -/
def asTheHeader : Stm := .all [must 478 (eq (at_ zTotal) (w8 ixd hTotal)), same 479 32 (lit zRoot) ixd 0 hExits]

/-- The check at `yCheck` is of the vault's next batch and those after it up to the header's, from the vault's state. What they pay is what it was told; a header says that of its own batch alone. Who carried it
is whom the settler's exits are for. -/
def proved : Stm := .all [
  owned 470 check, ofBatch, must 471 (eq (w8 check (cw 0)) (.lit checkTag)), must 472 (eq (w8 check (cw kPhase)) (lit kSettled)),
  same 473 32 check ixd (bw bVault) hInstance, must 474 (eq (w8 check (bw bSeq)) (field vault vSeq)),
  same 475 32 check vault (bw bPre) (aData + vState), allZero 475 18 vault (aData + vState + 32), same 476 32 check ixd (bw bPost) hPost, allZero 476 18 ixd (hPost + 32),
  must 477 (eq (w8 check (bw bInbox)) (w8 ixd hInbox)), same 477 32 check ixd (bw bChain) hChain,
  put zTotal (w8 check (bw bTotal)), exitsRoot, .unless (ne (at_ zMany) 0) asTheHeader, put zSettler (check + lit (cw kPayer))]

/-- The batch is what the stakers certified, whose block is the 32 bytes after the header; or the committee's quorum signed for it, whose roster follows the number of the instruction with
the signatures. -/
def certified : Stm := .all [
  put yFound (noBody vault (aData + vCommittee)),
  .unless (ne (at_ yFound) 0) <| .all [
    must 480 (eq (at_ zLong) (lit (1 + headerLen + 32))), must 481 (lt (w8 ixd hSeq) (field vault vFinal)),
    putName 0 "SSQCBTC1", hash (lit yNode) [(lit (nameAt 0), 8), (ixd + lit (1 + headerLen), 32), (lit zDigest, 32)], same 482 32 (lit yNode) (at_ zBatch) 0 aData],
  .unless (eq (at_ yFound) 0) <| .all [
    must 480 (lt (lit (1 + headerLen)) (at_ zLong)), put wVault vault, put wSys (acct 5),
    put (wWord) (.lit (word "SSQCERT1")), copy 32 (lit (wWord + 8)) (lit zDigest),
    put wHolders (ixd + lit (2 + headerLen)), put wN (.bin .rsh (at_ zLong - lit (2 + headerLen)) 5), must 483 (eq (.bin .lsh (at_ wN) 5) (at_ zLong - lit (2 + headerLen))),
    vouchedBy "SSQMEMB1" (1 + headerLen) (w4 vault (aData + vCommittee + 104)) (w4 vault (aData + vCommittee + 112)) (aData + vCommittee + 72) 40]]

/-- What the header says of the batch, against the vault. -/
def headerTests : Stm := .all [
  same 490 32 ixd vault hInstance aKey, must 491 (eq (w8 ixd hEpoch) (field vault vCommittee)), must 492 (le (field vault vSeq) (w8 ixd hSeq)), must 492 (lt (w8 ixd hSeq - field vault vSeq) (lit mostAtOnce)),
  must 494 (le (field vault vInbox) (w8 ixd hInbox)), must 495 (le (w8 ixd hInbox) (field vault vResolved)),
  -- Who sends this, the vault, the batch's record and the check are four; the two entries may be one.
  apart 643 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4)],
  .unless (lt (at_ countAt) 8) <| apart 643 [(0, 7), (1, 7), (2, 7), (3, 7), (4, 7)]]

/-- The vault's trail goes on over the digests that are brought, to `zTrail`. -/
def rollStep : Stm := .all [hash (lit zTrail) [(lit (nameAt 0), 8), (lit zTrail, 32), (broughtAt (at_ yI), 32)], put yI (at_ yI + 1)]
def rolled : Stm := .all [
  copy 32 (lit zTrail) vault 0 (aData + vLastBatch), putName 0 "SSQTRAIL", put yI 0,
  .unless (eq (at_ zMany) 0) <| .loop rollStep (lt (at_ yI) (at_ zMany))]

/-- The batches before the header's: how many, that the data end with their digests, and that the header names these after all that settled. Where there is none, its state before is the vault's; else the check
compares its own. -/
def ahead : Stm := .all [
  put zMany (w8 ixd hSeq - field vault vSeq), must 496 (lt (lit headerLen + .bin .lsh (at_ zMany) 5) ixl), put zLong (ixl - .bin .lsh (at_ zMany) 5),
  .unless (ne (at_ zMany) 0) <| same 493 50 ixd vault hPre (aData + vState),
  rolled, same 497 32 (lit zTrail) ixd 0 hTrail]

/-- Each digest that was brought goes to the place of its number in the vault's history, and the header's to its own. -/
def historyStep : Stm := .all [put zAt (placeOf (w8 ixd hSeq - at_ zMany + at_ yI)), copy 32 (at_ zAt) (broughtAt (at_ yI)) aData, put yI (at_ yI + 1)]
def history : Stm := .all [
  put yI 0, .unless (eq (at_ zMany) 0) <| .loop historyStep (lt (at_ yI) (at_ zMany)), copy 32 (at_ zBatch) (lit zDigest) aData]

/-- The tip is the vault's own, or some blocks lead to it, in no slot that is still to come. The least density after them is at `tLeast`. -/
def tipTests : Stm := .all [
  put tOld (vault + lit (aData + vTip)), put tNew (ixd + lit hTip), put tLeast (w4 vault (aData + vDensity)),
  .unless (ne (w1 vault (aData + vEntries)) 1) <| same 620 38 ixd vault hTip (aData + vTip),
  .unless (eq (w1 vault (aData + vEntries)) 1) <| .all [
    must 621 (le (field vault vGenesis) (at_ zNow)), must 621 (ne (field vault vSlotLen) 0),
    .unless (eq (w8 ixd (hTip + 8)) 0) <| .all [
      must 622 (le (field vault vSlotLen) (lit maxSlotLen)), must 622 (le (w8 ixd (hTip + 8)) (at_ zNow)), must 622 (lt (at_ zNow) (.lit 0x40000000000000)),
      must 622 (le (w8 ixd (hTip + 8) * field vault vSlotLen) (at_ zNow - field vault vGenesis))],
    .call fSpan]]
where fSpan := 10

/-- No entry is left behind that has waited longer than the window, and than the keys of what was sealed before it may take. Slots of the queue only grow, so its first speaks for the rest. -/
def waitTests : Stm := .unless (.mk .ge (w8 ixd hInbox) (field vault vDeposits)) <| .all [
  put xRecord (acct 4), isEntry, must 623 (eq (w8 (at_ xRecord) (aData + dIndex)) (w8 ixd hInbox)),
  put zUntil (w8 (at_ xRecord) (aData + dSlot)), addTo zUntil (field vault vWindow), addTo zUntil (field vault vKeys), must 624 (le (at_ zNow) (at_ zUntil))]

/-- The lamports of the entries taken so far, at `zSum`, by the record of the last of them. Its address says that it is the vault's, and so its chain names every entry before it. -/
def takenSum : Stm := .all [
  .unless (ne (w8 ixd hInbox) (field vault vInbox)) <| same 625 32 ixd vault hChain (aData + vInboxChain) ++ put zSum (field vault vTaken),
  .unless (eq (w8 ixd hInbox) (field vault vInbox)) <| .all [
    put zUntil (w8 ixd hInbox - 1), putName 0 "SSQDEPST", findPda [(lit (nameAt 0), 8), (vault + lit aKey, 32), (lit zUntil, 8)], isPda 626 (acct 3),
    must 627 (.mk .ge (w8 (acct 3) aLen) (lit depositLen)), owned 629 (acct 3), same 628 32 (acct 3) ixd (aData + dChain) hChain, put zSum (w8 (acct 3) (aData + dSum))]]

/-- Data: the header; then the number of the instruction with the signatures and the roster, or in a vault of the stakers the digest of the block, or in one of entries alone nothing; and last the digests of the
batches before the header's that have not settled, in order. Accounts: prover (signer), vault, batch record, the record of the last entry taken, that of the first left behind, instructions sysvar, System program, and
the check, when the vault names a step ledger. Whoever has these settles the batches. -/
def settle : Stm :=
  let v := vault
  .all [
    must 630 (le 7 (at_ countAt)), must 631 (lt (lit headerLen) ixl), put zProver (acct 0), put xVault (acct 1), put zRecord (acct 2), signer 632 (at_ zProver), isSystem 633 (acct 6),
    isLive v, headerTests, ahead,
    putName 0 "SSQHEAD3", hash (lit zDigest) [(lit (nameAt 0), 8), (ixd + 1, lit headerLen)],
    -- The name of all batches up to this one.
    putName 0 "SSQTRAIL", hash (lit zTrail) [(lit (nameAt 0), 8), (lit zTrail, 32), (lit zDigest, 32)],
    -- Where the digest of this batch goes, and what the stakers certified of it is.
    put zBatch (placeOf (w8 ixd hSeq)),
    .unless (ne (w1 v (aData + vEntries)) 1) <| .all [
      -- Nobody's word: a proof that the batch is of entries alone, and of one at least. What it is of is on this chain, so it publishes nothing.
      must 634 (eq (at_ countAt) 8), must 635 (eq ixl (lit (1 + headerLen))), allZero 636 144 ixd hZoda, put yCheck (acct 7), proved, must 637 (eq (w8 check (bw bEntries)) 1)],
    .unless (eq (w1 v (aData + vEntries)) 1) <| .all [
      certified,
      put yFound (.bin .or (.bin .or (field v vExecution) (field v (vExecution + 8))) (.bin .or (field v (vExecution + 16)) (field v (vExecution + 24)))),
      -- Its committee's word is on what this one header says, and that is not what the others pay.
      .unless (ne (at_ yFound) 0) <| .all [must 638 (eq (at_ countAt) 7), must 644 (eq (at_ zMany) 0), put zTotal (w8 ixd hTotal), copy 32 (lit zRoot) ixd 0 hExits, put zSettler (at_ zProver + lit aKey)],
      .unless (eq (at_ yFound) 0) <| .all [must 639 (eq (at_ countAt) 8), put yCheck (acct 7), proved]],
    clock, put zNow slotNow, tipTests, waitTests, takenSum,
    -- What is paid is covered by what batches took in.
    must 640 (le (at_ zTotal) (.lit 0xffffffffffffffff - field v vExited)), put zSum2 (field v vExited + at_ zTotal), must 641 (le (at_ zSum2) (at_ zSum)),
    must 642 (ne (w8 ixd hSeq) (.lit 0xffffffffffffffff)),
    -- Without exits there is nothing to claim. The record is at the number of the first of the batches.
    .unless (eq (at_ zTotal) 0) <|
      let b := at_ zRecord
      .all [
        putName 0 "SSQBATCH", create (at_ zProver) b [(lit (nameAt 0), 8), (v + lit aKey, 32), (v + lit (aData + vSeq), 8)] (lit batchLen),
        .st .b8 b aData (.lit (word "SSQBATCH")), copy 32 b (lit zDigest) (sf 8), copy 32 b (lit zRoot) (sf bExits), copy 32 b (at_ zSettler) (sf 72), copy 32 b (at_ zProver) (sf bPayer) aKey,
        .st .b8 b (sf bLeft) (at_ zTotal)],
    copy 50 v ixd (aData + vState) hPost, copy 32 v (lit zTrail) (aData + vLastBatch), .st .b8 v (aData + vSeq) (w8 ixd hSeq + 1),
    .st .b8 v (aData + vInbox) (w8 ixd hInbox), copy 32 v ixd (aData + vInboxChain) hChain, .st .b8 v (aData + vTaken) (at_ zSum), .st .b8 v (aData + vExited) (at_ zSum2),
    copy 38 v ixd (aData + vTip) hTip, .st .b4 v (aData + vDensity) (at_ tLeast), .st .b8 v (aData + vSettled) (at_ zNow), history]

/-- The words of a settlement: the signatures' check has the first of the handler's own (up to `own + 192`, and the word that is signed), of which the vault's place is none, and those of
`Settle` come after. -/
example : wWord + 160 ≤ yPayer ∧ zTrail + 32 ≤ heap + 32768 ∧ [wVault, wData, wLen, wI, wEntry, wKey, wK, wFound, wSeen, wHolders, wN, wSys, wCount, wEnd].all (· != xVault) := by decide

end SolanaLift.Vault.Settle
