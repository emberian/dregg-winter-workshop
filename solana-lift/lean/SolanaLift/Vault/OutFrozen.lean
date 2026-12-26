-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.OutKeys

/-!
# The ways out of a frozen vault for accounts of keys

`Moves.escape`, `Moves.leave` and `Moves.below` of `PanZk.Zkvm.SolanaSquaredBook.WindOut` (`bridge.rs`: `escape`, `leave`, `escape_unmade`, `escape_below`):

* `escapeKey`: an account of a key of the last settled state, by what `OutKeys` asks of its kind, or by a leg of a proof under its own key (`leaveS`);
* `unmade`: lamports that wait at the address of an account of a key which was not made, as that account's would leave;
* `below`: an account of a ledger below, as deep as one transaction opens, charged to it and to every ledger it lies in: the program's side of `SolanaSquaredBook.LedgersOut`.

What left the account of a key is in one record of its address, whichever way it went (`wPaid` and what follows it). A Solana account is `Life.escape`'s.
-/

namespace SolanaLift.Vault.Out
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Crossing

set_option autoImplicit false

def opUnmade := 94
def opBelow := 83

/-- The record of what left the account, or the instance; whose address it is of. -/
def oWent := own + 2736
/-- Of a leg by a proof: how many there were, where the account stands, its nonce, the ledger's slot, and what the leg says. -/
def oLegs := own + 2744
def oStands := own + 2752
def oNonce := own + 2784
def oSlot := own + 2792
def oCheck := own + 2800
def oSaid := own + 2808
def oNow := own + 2816
def oTx := own + 2824
def oLeg := own + 2856
def oZero := own + 2888
/-- What the address of an account that was not made is of; what is held for a ledger below, and the address of the first. -/
def oUnmade := own + 2920
def oPort := own + 2928
def oInst := own + 2936

def went_ : E := at_ oWent

/-! ## An account, and what left it -/

/-- The account's kind of key is one that `oKind` may ask, and its lamports are at `oLam`: `tag`, `kept` and `held` are the first words of its record's third and last blocks and the second of the
last. The owner of a program has the whole only where there is no floor, and where there is one runs the program. -/
def keyed (tag kept held : E) : Stm := .all [
  need 750 [eq tag 5, eq tag 6], need 751 [ne (at_ oKind) (lit kOwner), eq tag 5], need 751 [ne (at_ oKind) (lit kRuns), eq tag 6],
  put oLam 0, .unless (eq kept 0) <| put oLam held, must 752 (ne (at_ oLam) 0), must 752 (lt (at_ oLam) (.lit limit))]

/-- The record that was opened is of such an account. -/
def account : Stm := .all [
  keyed (w8 rec_ 64) (w8 rec_ 160) (w8 rec_ 168), copy 32 (lit oKey) rec_, copy 32 (lit oVk) rec_ 0 32, copy 32 (lit oCm) rec_ 0 128]

def wentSeeds (place : Nat) : List (E × E) := [(lit (nameAt 0), 8), (vault + lit aKey, 32), (lit place, 32)]

/-- `s` where the account's record is there: it is at the address of the account's own, which is at `place`. -/
def wentIn (place : Nat) (s : Stm) : Stm := .all [
  putName 0 "SSQWENT1", ifOwned went_ (.all [findPda (wentSeeds place), isPda 753 went_, must 754 (eq (w8 went_ aData) (.lit (word "SSQWENT1"))), must 754 (eq (w8 went_ aLen) (lit wentLen)), s]) .skip]

/-- The record is there from now on, and what left is `paid`. -/
def wentOut (place : Nat) (paid : E) : Stm := .all [
  putName 0 "SSQWENT1", ifOwned went_ .skip (.all [create (at_ xLander) went_ (wentSeeds place) (lit wentLen), .st .b8 went_ aData (.lit (word "SSQWENT1"))]), .st .b8 went_ wPaid paid]

/-- The vault pays `xAmount` to `key`: out of what batches took in and did not pay, never out of an exit or an entry that no batch took. -/
def paysOut : Stm := .all [
  must 755 (le (field vault vExited) (field vault vTaken)), draw vEscaped (at_ xAmount) (field vault vTaken - field vault vExited), credit 756 key (at_ xAmount)]

/-- The last settled state is open, of four words and nothing after them. -/
def settled : Stm := .all [copy 32 (lit zState) vault 0 (aData + vState), allZero 757 18 vault (aData + vState + 32), put zInbox (field vault vInbox)]

/-! ## By a proof -/

/-- How long after the slot that a proof is for it is shown at most. -/
def proofAge := 9000

/-- One leg of the account, by a finished check of its proof (`exitLeg`). Data: the commitment after it, the lamports it releases, and the slot it is for. -/
def leaveS : Stm :=
  let c := at_ oCheck
  let d := at_ oSaid
  let up (b : E) (ob : Nat := 0) : Stm := compress fPermute (lit oLeg) (lit oLeg) b 0 0 ob
  .all [
    put oCheck (acct 5), owned 760 c, otherKey 761 c key, must 762 (eq (at_ xLeft) 48), next 762 oSaid 48,
    must 763 (.mk .ge (w8 c aLen) (lit (8 * (Settle.headWords + Settle.statementLen)))), must 763 (eq (w8 c (Settle.cw 0)) (.lit Settle.checkTag)), must 763 (eq (w8 c (Settle.cw Settle.kPhase)) (lit Settle.kDone)),
    clock, must 764 (le (field vault vSettled) (w8 d 40)), must 764 (le (w8 d 40) slotNow), must 764 (le (slotNow - w8 d 40) (lit proofAge)),
    put oPaid 0, put oLegs 0, copy 32 (lit oStands) (lit oCm),
    wentIn oKey (.all [
      -- Who made a proof did not know what was shown of the account since.
      must 765 (eq (w8 went_ wShown) 0), put oPaid (w8 went_ wPaid), put oLegs (w8 went_ wLegs), .unless (eq (at_ oLegs) 0) <| copy 32 (lit oStands) went_ 0 wStands]),
    put xAmount (w8 d 32), must 766 (le (at_ oPaid) (at_ oLam)), must 766 (le (at_ xAmount) (at_ oLam - at_ oPaid)),
    put oSlot (w8 (at_ zOpening) 80), must 767 (le (at_ oSlot) (.lit 0xffffffffffffffff - (w8 d 40 - field vault vSettled))), put oSlot (at_ oSlot + (w8 d 40 - field vault vSettled)),
    put oNonce (w8 rec_ 72 + at_ oLegs),
    -- The transaction: who is paid; and then the leg.
    zero 32 (lit oZero), zero 32 (lit oLast), put oLast 12,
    compress fPermute (lit oTx) (lit oZero) vault 0 0 aKey, compress fPermute (lit oTx) (lit oTx) (lit oKey), compress fPermute (lit oTx) (lit oTx) key 0 0 aKey, compress fPermute (lit oTx) (lit oTx) (lit oLast),
    compress fPermute (lit oLeg) (lit oZero) (lit oTx), up (lit oKey), up d, put oLast (0 - at_ xAmount), up (lit oLast), up (lit oStands), up (lit oVk), up vault aKey,
    put oLast 1, put (oLast + 8) (at_ oNonce), put (oLast + 16) (at_ oSlot), up (lit oLast),
    same 768 32 c (lit oLeg) (Settle.bw Settle.bPre),
    begin fAbsorb "solana-squared.vk.book/v1", part fAbsorb (c + lit (Settle.cw Settle.kKey)) 32, finish fPermute, same 769 32 (lit lanes) (lit oVk),
    wentOut oKey (at_ oPaid + at_ xAmount), .st .b8 went_ wLegs (at_ oLegs + 1), copy 32 went_ d wStands]

/-! ## The handlers -/

/-- Data: how the account asks, the opening of its record, and what its kind shows. Accounts: payer (signer), vault, the record of what left the account, whom it is paid to, System program, and the
instructions sysvar or the check of a proof. -/
def escapeKey : Stm := .all [
  must 720 (eq (at_ countAt) 6), must 721 (le (lit (2 + Life.openingLen)) ixl), put oKind (w1 ixd 1), isSystem 722 (acct 4),
  put xLander (acct 0), put xVault (acct 1), put oWent (acct 2), put xKey (acct 3), put oSys (acct 5), otherKey 723 key vault, otherKey 724 key went_,
  apart 725 [(0, 1), (0, 2), (1, 2)], isFrozen vault,
  settled, put xAt (ixd + 2), put xLeft (ixl - 2), .call fAccount, account,
  .unless (ne (at_ oKind) (lit kProved)) leaveS,
  .unless (eq (at_ oKind) (lit kProved)) <| .all [
    copy 32 (lit oName) vault 0 aKey, put oPaid 0, wentIn oKey (put oPaid (w8 went_ wPaid)), .call fTakes, wentOut oKey (at_ oPaid + at_ xAmount)],
  paysOut]

/-- A Solana account of the last state at its own address, or an account of a key. -/
def escape : Stm := .all [
  need 600 [eq (at_ countAt) 5, eq (at_ countAt) 6], must 601 (le (lit (2 + Life.openingLen)) ixl),
  .ite (eq (w1 ixd 1) 0) Life.escape escapeKey]

/-- The digest of an account of the System program without data (`emptyData`). -/
def emptyData : List UInt64 := [0x8d0d4daa0a22a69f, 0xd2225da9f93fa9ce, 0x2963a44310df515a, 0x6125b3c4f7c0e17f]
def unmadeLen := 105

/-- Lamports at the address of a key whose account was not made. The record there is of lamports alone, as a Solana account's that has nothing: that it was paid is noted with those, so what was paid one way is not
paid the other. Data: how the account would ask, the opening, whether it would have a floor, its key, floor, first commitment and number, and what its kind shows. Accounts: payer (signer), vault, the
record that the address was paid, the record of what left this one, whom it is paid to, System program, the instructions sysvar. -/
def unmade : Stm :=
  let u := at_ oUnmade
  .all [
    must 770 (eq (at_ countAt) 7), must 771 (le (lit (2 + Life.openingLen + unmadeLen)) ixl), put oKind (w1 ixd 1), isSystem 772 (acct 5),
    put xLander (acct 0), put xVault (acct 1), put xRecord (acct 2), put oWent (acct 3), put xKey (acct 4), put oSys (acct 6),
    otherKey 773 key vault, otherKey 773 key (at_ xRecord), otherKey 773 key went_, apart 774 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], isFrozen vault,
    settled, put xAt (ixd + 2), put xLeft (ixl - 2), .call fAccount, next 771 oUnmade unmadeLen,
    -- Of lamports alone.
    SealedQueue.isKey 775 rec_ 32 emptyData, must 775 (eq (w8 rec_ 64) 1), allZero 775 112 rec_ 80,
    -- The account that would have been made of them.
    must 776 (le (w1 u) 1), .unless (ne (w1 u) 0) <| allZero 776 32 u 33,
    keyed (w1 u + 5) 1 (w8 rec_ 72), copy 32 (lit oKey) rec_, copy 32 (lit oVk) u 0 1, copy 32 (lit oCm) u 0 65,
    zero 32 (lit oZero), zero 32 (lit oLast), put oLast (w1 u + 5), put (oLast + 8) (w8 u 97),
    compress fPermute (lit oLeg) (lit oZero) (lit oVk), compress fPermute (lit oLeg) (lit oLeg) u 0 0 33, compress fPermute (lit oLeg) (lit oLeg) (lit oCm), compress fPermute (lit oLeg) (lit oLeg) (lit oLast),
    same 777 32 (lit oLeg) (lit oKey),
    copy 32 (lit oName) vault 0 aKey, put oPaid 0, wentIn oKey (put oPaid (w8 went_ wPaid)), .call fTakes,
    -- Whoever gives another account for the record finds that the address was paid.
    .unless (ne (at_ oPaid) 0) (leavePlace (lit oKey)),
    put oSaid (at_ oPaid + at_ xAmount),
    .unless (eq (.bin .or (at_ oPaid) (.bin .xor (at_ oSaid) (at_ oLam))) 0) <| wentOut oKey (at_ oSaid),
    paysOut]

/-! ## Out of a ledger below -/

/-- How many ledgers the account lies in below the vault's, and one of them; its record of what left it, its name, and for each and the account itself its name and what is held for it. -/
def dN := own + 2968
def dI := own + 2976
def dRecord := own + 2984
def dName := own + 2992
def dNames := own + 3024
def dMost := own + 3184
/-- As deep as one transaction opens (`wind_out::MAX_WAY`). -/
def maxWay := Consent.maxWay

def name_ : E := lit dNames + .bin .lsh (at_ dI) 5
def most_ : E := lit dMost + .bin .lsh (at_ dI) 3
/-- The account of the instruction that comes `n` after the sixth and the ledgers so far. -/
def after_ (n : Nat) : E := w8 (lit (table + 8 * (5 + n)) + .bin .lsh (at_ dI) 3)
def belowSeeds : List (E × E) := [(lit (nameAt 0), 8), (vault + lit aKey, 32), (lit dName, 32)]

/-- What left the account number `dI` on the way is at `out`, by the record that is given for it: nothing where there is none. -/
def leftOf (out : Nat) : Stm := .all [
  put dRecord (after_ 0), copy 32 (lit dName) name_, put out 0, putName 0 "SSQPORTS",
  ifOwned (at_ dRecord) (.all [findPda belowSeeds, isPda 788 (at_ dRecord), must 788 (eq (w8 (at_ dRecord) aLen) 16), must 788 (eq (w8 (at_ dRecord) aData) (.lit (word "SSQPORTS"))), put out (w8 (at_ dRecord) (aData + 8))]) .skip]

/-- Into the ledger that an account of the one before is (`Nested.into`). -/
def inside : Stm := .all [
  .call fAccount, need 785 [eq (w8 rec_ 64) 5, eq (w8 rec_ 64) 6],
  compress fPermute (lit oName) (lit oZero) (lit oName), compress fPermute (lit oName) (lit oName) rec_, copy 32 name_ (lit oName),
  copy 32 (lit zState) rec_ 0 128, put oPort 0, .unless (eq (w8 rec_ 160) 0) <| put oPort (w8 rec_ 168), .st .b8 most_ 0 (at_ oPort),
  -- The first is where its proofs left it.
  .unless (ne (at_ dI) 0) <| .all [
    copy 32 (lit oInst) rec_, put oSaid 0, wentIn oInst (.all [put oSaid (w8 went_ wPaid), .unless (eq (w8 went_ wLegs) 0) <| copy 32 (lit zState) went_ 0 wStands])],
  took, put dI (at_ dI + 1)]

/-- What the account is paid is counted in the record of number `dI` on the way: no more than there is, by every way together. -/
def charged : Stm := .all [
  put dI (at_ dI + 1), leftOf oSaid, otherKey 783 key (at_ dRecord), must 787 (le (at_ oSaid) (w8 most_)), must 787 (le (at_ xAmount) (w8 most_ - at_ oSaid)),
  ifOwned (at_ dRecord) .skip (.all [create (at_ xLander) (at_ dRecord) belowSeeds 16, .st .b8 (at_ dRecord) aData (.lit (word "SSQPORTS"))]),
  .st .b8 (at_ dRecord) (aData + 8) (at_ oSaid + at_ xAmount)]

/-- An account of a ledger below, at any depth to `maxWay` (`LedgersOut.Goes.below`): one of a key, whose holder signs for the ledger it is in, or lamports alone at the address of a Solana account. Data, itself in the
instruction or in an account: how many ledgers it lies in below the vault's; for each the opening of its record and how many entries it had taken in; how the account asks, the opening of its record, and what its kind shows.
Accounts: payer (signer), vault, whom it is paid to, System program, the account that has what is not in the instruction, the record of what left the first of the ledgers, those of the others and of the account, and
for one of a key the instructions sysvar or the run that read a one-time signature. -/
def below : Stm := .all [
  must 780 (.mk .ge (at_ countAt) 7), must 781 (le 2 ixl), isSystem 782 (acct 3),
  put xLander (acct 0), put xVault (acct 1), put xKey (acct 2), put xFrom (acct 4), put oWent (acct 5),
  otherKey 783 key vault, otherKey 783 key went_, apart 784 [(0, 1)], isFrozen vault,
  put xAt (ixd + 1), put xLeft (ixl - 1), brought, put xAt (at_ xBytes), put xLeft (at_ xLen),
  must 786 (ne (at_ xLeft) 0), put dN (w1 (at_ xAt)), put xAt (at_ xAt + 1), put xLeft (at_ xLeft - 1),
  must 786 (ne (at_ dN) 0), must 786 (le (at_ dN) (lit maxWay)), must 780 (le (at_ dN + 6) (at_ countAt)),
  settled, copy 32 (lit oName) vault 0 aKey, zero 32 (lit oZero), put dI 0, .loop inside (ne (at_ dI) (at_ dN)),
  must 786 (ne (at_ xLeft) 0), put oKind (w1 (at_ xAt)), put xAt (at_ xAt + 1), put xLeft (at_ xLeft - 1), .call fAccount,
  .unless (eq (at_ oKind) (lit kSelf)) account,
  -- Lamports that were sent there: an account that came down has another digest, and one with data is not paid.
  .unless (ne (at_ oKind) (lit kSelf)) <| .all [
    SealedQueue.isKey 789 rec_ 32 emptyData, must 789 (eq (w8 rec_ 64) 1), put oLam (w8 rec_ 72), must 752 (ne (at_ oLam) 0), must 752 (lt (at_ oLam) (.lit limit)), copy 32 (lit oKey) rec_],
  copy 32 (lit dName) (lit oName), compress fPermute (lit dName) (lit oZero) (lit dName), compress fPermute (lit dName) (lit dName) (lit oKey), copy 32 name_ (lit dName), .st .b8 most_ 0 (at_ oLam),
  leftOf oPaid, must 787 (lt (at_ oPaid) (at_ oLam)),
  .unless (eq (at_ oKind) (lit kSelf)) <| .all [must 780 (eq (at_ countAt) (at_ dN + 7)), put oSys (after_ 1), .call fTakes],
  .unless (ne (at_ oKind) (lit kSelf)) <| .all [
    must 780 (eq (at_ countAt) (at_ dN + 6)), must 790 (eq (at_ xLeft) 0), same 790 32 key (lit oKey) aKey 0, ifOwned key (must 791 (eq (lit 0) 1)) .skip, put xAmount (at_ oLam - at_ oPaid)],
  -- It is charged to every ledger that it lies in, and to it; and the proofs of the first do not go on from here.
  must 787 (le (at_ oSaid) (at_ dMost)), must 787 (le (at_ xAmount) (at_ dMost - at_ oSaid)), wentOut oInst (at_ oSaid + at_ xAmount), .st .b8 went_ wShown (w8 went_ wShown + 1),
  put dI 0, .loop charged (ne (at_ dI) (at_ dN)),
  paysOut]

example : oInst + 32 ≤ dN ∧ dNames + 32 * (maxWay + 1) ≤ dMost ∧ dMost + 8 * (maxWay + 1) ≤ pStack ∧ sW + 8 ≤ oWent := by decide

end SolanaLift.Vault.Out
