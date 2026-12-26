-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Crossing

/-!
# An account out of the last settled state of a dead instance

`Step.escape` of `PanZk.Zkvm.AccountHomes`. The state is opened at the account's place (`accountF`, `dsig_solana_wire::wind_out::account`), and where the account went on into an instance
further down, that instance's record is opened in the same state and the account in the instance's own, at most twice (`dsig_solana_wire::crossing::find`). An account is paid once, and no more
comes out of an instance below than the ledger it is settled on holds for it.

No two addresses share a place (`SolanaSquaredBook.Places`): an account's place is a hash of its whole address, and where others share a digit of it a tree of them lies under that leaf. What is
noted here of an account, that it was paid or what left it, is in a record of its whole address too. So nobody's address stands in the way of another's.
-/

namespace SolanaLift.Vault.Crossing
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

def fSealedIn := 6
def fLanded := 7
def fAccount := 8

/-- The state that is open and how many entries it took in; the opening, whose record is at `zRec`. -/
def zState := own + 400
def zInbox := own + 432
def zOpening := own + 440
/-- The digit of the place in the tree that is climbed, and how many levels of it are done. -/
def zPlace := own + 448
def zLevel := own + 456
def zDepth := own + 464
def zI := own + 472
def zX := own + 480
def zLamports := own + 512
def zName := own + 520
def zTo := own + 560
def zMark := own + 568
def zGone := own + 576
/-- For each instance on the way its address in the vault's ledger, if it is the first, and else its name; what is held for it, and what comes out of it. -/
def zBelow := own + 600
/-- For a moment: `accountF` and `ifOwned` use it. -/
def zOne := own + 712
def zPort := own + 720
/-- The lamports before the instance that is gone into. -/
def zBefore := own + 728
/-- The place of the opened record's address, eight digits of 32 bits; the siblings in the tree that is climbed; and how many trees there are still to climb. -/
def zHome := own + 800
def zSibs := own + 832
def zTree := own + 840

def limit : UInt64 := 0x4000000000000000

/-- `n` bytes of the data, at `out`. -/
def next (r out n : Nat) : Stm := .all [
  must r (.mk .ge (at_ xLeft) (lit n)), put out (at_ xAt), put xAt (at_ xAt + lit n), put xLeft (at_ xLeft - lit n)]

def rec_ : E := at_ zOpening + 96

/-- The node at `xNode` and its sibling, in the order that the place's bit says. -/
def level : Stm :=
  let n := lit xNode
  let s := at_ zSibs + .bin .lsh (at_ zLevel) 5
  .all [
    put zOne (.bin .and (.bin .rsh (at_ zPlace) (at_ zLevel)) 1),
    .unless (ne (at_ zOne) 0) <| compress fPermute n n s,
    .unless (ne (at_ zOne) 1) <| compress fPermute n s n,
    put zLevel (at_ zLevel + 1)]

/-- The next tree, from the leaf at `xNode` to its root: 32 siblings of the data, and the digit number `zTree` of the place. Unless it was the last, the tree is a leaf of the one above by its digest after zeros. -/
def tree : Stm :=
  let n := lit xNode
  .all [
    put zTree (at_ zTree - 1), next 338 zSibs 1024, put zPlace (w4 (lit zHome + .bin .lsh (at_ zTree) 2)), put zLevel 0,
    .loop level (lt (at_ zLevel) 32),
    .unless (eq (at_ zTree) 0) <| .all [zero 32 (lit xDigest), compress fPermute n (lit xDigest) n]]

/-- The digest at `xNode` goes up from the leaf of the place `zHome` to the root of the map (`SolanaSquaredBook.climbs`). Data: how many trees there are on the way, one to eight; the siblings in each, the undermost first and
each from the leaf up. -/
def rise : Stm := .all [
  next 336 zTree 8, put zTree (w8 (at_ zTree)), must 337 (ne (at_ zTree) 0), must 337 (le (at_ zTree) 8),
  .loop tree (ne (at_ zTree) 0)]

/-- The record at `zOpening + 96` is of an account of the state `zState`, `zInbox`. The opening: the roots of the done transactions and of the registry; the ledger's vault, fees, slot
and bond pool; the record's six blocks; and what `rise` reads. The first of the record's hashes is the place of its address. -/
def accountF : Stm :=
  let o := at_ zOpening
  let n := lit xNode
  .all [
    next 340 zOpening (96 + 192), zero 32 n, compress fPermute n n rec_, copy 32 (lit zHome) n,
    .all <| (List.range' 1 5).map fun i => compress fPermute n n rec_ 0 0 (32 * i),
    rise,
    -- The accounts, the done and the fees with the entries taken in; that, the registry and the rest.
    zero 32 (lit xDigest), compress fPermute n (lit xDigest) n, compress fPermute n n o,
    put xDigest (w8 o 72), put (xDigest + 8) (at_ zInbox), compress fPermute n n (lit xDigest),
    zero 32 (lit xDigest), compress fPermute n (lit xDigest) n, compress fPermute n n o 0 0 32,
    put xDigest (w8 o 64), put (xDigest + 8) (w8 o 80), put (xDigest + 16) (w8 o 88), compress fPermute n n (lit xDigest),
    same 341 32 n (lit zState)]

/-- The account that leaves, in the state that is open: its digest goes to `zX` and its lamports are added to what comes out. -/
def sees : Stm := .all [
  .call fAccount, same 342 32 rec_ key 0 aKey, must 343 (eq (w8 rec_ 64) 1), must 344 (lt (w8 rec_ 72) (.lit limit)), copy 32 (lit zX) rec_ 0 32,
  must 345 (le (w8 rec_ 72) (.lit 0xffffffffffffffff - at_ zLamports)), put zLamports (at_ zLamports + w8 rec_ 72)]

/-- `SolanaSquared account gone below`: who has the place of an account that went on; and `SolanaSquared bridge program v1.`. -/
def belowAt := own + 736
def bridgeAt := own + 768

/-- `a` where this program owns the account, and else `b`. -/
def ifOwned (p : E) (a b : Stm) : Stm :=
  let d (i : Nat) : E := .bin .xor (w8 p (aOwner + 8 * i)) (w8 pid (8 * i))
  .all [put zOne 0, .unless (ne (.bin .or (.bin .or (d 0) (d 1)) (.bin .or (d 2) (d 3))) 0) (put zOne 1),
    .unless (ne (at_ zOne) 1) a, .unless (ne (at_ zOne) 0) b]

/-- What left the account of a key since the freeze is in a record of its address (`Went`): how much, by whatever way; how many legs proofs have moved it; the commitment after the last of those; and
how much was shown of it that it holds for others, after which no proof goes on from there. -/
def wPaid := aData + 8
def wLegs := aData + 16
def wStands := aData + 24
def wShown := aData + 56
def wentLen := 64
/-- The record of the first instance on the way. -/
def went : E := acct 7

/-- The first instance's state is the one it stands at, where proofs moved it since the freeze; whether the record is its own is asked in `port`. -/
def stands (i : Nat) : Stm := if i = 0 then ifOwned went (.unless (eq (w8 went wLegs) 0) (copy 32 (lit zState) went 0 wStands)) .skip else .skip

/-- The record of instance `i` is opened in the state that is open, and then its own state is. Its address there, or the name, and what is held for it are noted. -/
def inst (i : Nat) : Stm :=
  let b := zBelow + 48 * i
  .all [
    .call fAccount, same 348 32 rec_ (at_ zGone), need 349 [eq (w8 rec_ 64) 5, eq (w8 rec_ 64) 6],
    if i = 0 then copy 32 (lit b) rec_ else copy 32 (lit b) (lit zName),
    copy 32 (lit zState) rec_ 0 128, stands i, put zPort 0, .unless (eq (w8 rec_ 160) 0) <| put zPort (w8 rec_ 168), put (b + 32) (at_ zPort)]

/-- How many entries it had taken in, the next word. -/
def took : Stm := .all [next 350 zInbox 8, put zInbox (w8 (at_ zInbox))]

/-- Into instance `i` further down. Data: its address, whose the account was, and the digest it left with; the instance's record in the same state; how many entries it had taken in. -/
def down (i : Nat) : Stm := .all [
  next 346 zGone 96, marked (at_ zMark) (lit belowAt) (at_ zGone) 96, same 347 32 (lit lanes) (lit zX),
  zero 32 (lit xDigest), compress fPermute (lit zName) (lit xDigest) (lit zName), compress fPermute (lit zName) (lit zName) (at_ zGone),
  inst i, took,
  put zBefore (at_ zLamports), sees,
  .all <| (List.range (i + 1)).map fun j => put (zBelow + 48 * j + 40) (at_ (zBelow + 48 * j + 40) + (at_ zLamports - at_ zBefore))]

/-- The record that the account with the address at `k` was paid is made. That it is there already refuses a second payment. -/
def leavePlace (k : E) : Stm :=
  let p := at_ xRecord
  .all [
    putName 0 "SSQESCAP", differ 352 32 p pid aOwner 0,
    create (at_ xLander) p [(lit (nameAt 0), 8), (vault + lit aKey, 32), (k, 32)] 8, .st .b8 p aData (.lit (word "SSQESCAP"))]

/-- What came out of instance `i` below since the freeze, in its record: never more than is held for it. The first is an account of the vault's ledger, whose key has other ways to what is held
for it, and there is one count of them all. -/
def port (i : Nat) : Stm :=
  let p := acct (7 + i)
  let b := zBelow + 48 * i
  let name := if i = 0 then "SSQWENT1" else "SSQPORTS"
  let seeds : List (E × E) := [(lit (nameAt 0), 8), (vault + lit aKey, 32), (lit b, 32)]
  .all [
    must 355 (le (at_ (b + 40)) (at_ (b + 32))), putName 0 name,
    ifOwned p (.all [findPda seeds, isPda 353 p, must 358 (eq (w8 p aLen) (if i = 0 then lit wentLen else 16)), must 356 (eq (w8 p aData) (.lit (word name)))]) (.all [create (at_ xLander) p seeds (if i = 0 then lit wentLen else 16), .st .b8 p aData (.lit (word name))]),
    must 354 (le (w8 p (aData + 8)) (.lit 0xffffffffffffffff - at_ (b + 40))), must 355 (le (w8 p (aData + 8) + at_ (b + 40)) (at_ (b + 32))),
    .st .b8 p (aData + 8) (w8 p (aData + 8) + at_ (b + 40)),
    if i = 0 then .st .b8 p wShown (w8 p wShown + 1) else .skip]

/-- Data, itself in the instruction or in an account: how many instances further down the account is; the opening of its record; for each instance what `down` reads; whether its program
there had given it to the bridge, and to go where; then whose it is and its bytes. Accounts: lander (signer), vault, the record that the account was paid, the account, shell, System program, the
account that has what is not in the instruction, for each instance below the record of what was paid out of it, and the record that the accounts of a new owner cross. -/
def escape : Stm := .all [
  must 360 (.mk .ge (at_ countAt) 7), put xLander (acct 0), put xVault (acct 1), put xRecord (acct 2), put xKey (acct 3), put xShell (acct 4), isSystem 361 (acct 5), put xFrom (acct 6),
  signer 362 (at_ xLander), fromApart 373 [vault, at_ xRecord, shell] ++ (apart 374 [(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)] ++
    (.unless (lt (at_ countAt) 8) (apart 374 [(0, 7), (1, 7), (2, 7), (3, 7), (4, 7)]) ++ .unless (lt (at_ countAt) 9) (apart 374 [(0, 8), (1, 8), (2, 8), (3, 8), (4, 8), (7, 8)]))), isFrozen vault, isShell, inPhase 363 pAway, ofVault,
  put xAt (ixd + 1), put xLeft (ixl - 1), brought, put xAt (at_ xBytes), put xLeft (at_ xLen),
  putText belowAt "SolanaSquared account gone below", putText bridgeAt "SolanaSquared bridge program v1.",
  must 364 (ne (at_ xLeft) 0), put zDepth (w1 (at_ xAt)), put xAt (at_ xAt + 1), put xLeft (at_ xLeft - 1), must 365 (le (at_ zDepth) 2),
  must 366 (le (at_ zDepth + 7) (at_ countAt)),
  -- The vault's state is a step ledger's: four words, and nothing after them.
  copy 32 (lit zState) vault 0 (aData + vState), allZero 367 18 vault (aData + vState + 32), put zInbox (field vault vInbox),
  put zMark (w8 shell (sf sMark)), put zLamports 0, copy 32 (lit zName) vault 0 aKey, zero 96 (lit zBelow),
  sees,
  .unless (lt (at_ zDepth) 1) (down 0), .unless (lt (at_ zDepth) 2) (down 1),
  -- Whether its program there had given it up, and to go where.
  must 368 (ne (at_ xLeft) 0), put zOne (w1 (at_ xAt)), put xAt (at_ xAt + 1), put xLeft (at_ xLeft - 1), must 369 (le (at_ zOne) 1), put zI (at_ zOne),
  .unless (eq (at_ zI) 0) <| next 370 zTo 32,
  ownerOf (at_ zDepth + 7), brought,
  .unless (lt (at_ zDepth) 1) <| fromApart 373 [acct 7], .unless (lt (at_ zDepth) 2) <| fromApart 373 [acct 8],
  .unless (ne (at_ zI) 0) <| marked (at_ zMark) (at_ xOwner) (at_ xBytes) (at_ xLen),
  .unless (ne (at_ zI) 1) <| .all [
    begin fAbsorb "solana-squared.guest/v1", absorbWord fAbsorb 8, absorbWord fAbsorb (at_ zMark), part fAbsorb (lit bridgeAt) 32, absorbWord fAbsorb (at_ xLen + 64),
    absorb fAbsorb (at_ zTo) 32, absorb fAbsorb (at_ xOwner) 32, absorb fAbsorb (at_ xBytes) (at_ xLen), finish fPermute],
  same 371 32 (lit lanes) (lit zX),
  leavePlace (key + lit aKey), .unless (lt (at_ zDepth) 1) (port 0), .unless (lt (at_ zDepth) 2) (port 1),
  must 372 (le (field vault vExited) (field vault vTaken)), put xAmount (at_ zLamports),
  draw vEscaped (at_ xAmount) (field vault vTaken - field vault vExited), put xTold 1, .call fLanded]

end SolanaLift.Vault.Crossing
