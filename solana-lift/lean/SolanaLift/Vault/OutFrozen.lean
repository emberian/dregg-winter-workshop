-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.OutKeys

/-!
# The ways out of a frozen vault for accounts of keys

`Moves.escape`, `Moves.leave` and `Moves.below` of `PanZk.Zkvm.SolanaSquaredBook.WindOut` (`bridge.rs`: `escape`, `leave`, `escape_unmade`, `escape_below`):

* `escapeKey`: an account of a key of the last settled state, by what `OutKeys` asks of its kind, or by a leg of a proof under its own key (`leaveS`);
* `unmade`: lamports that wait at the address of an account of a key which was not made, as that account's would leave;
* `below`: an account of a key of an instance below, once and whole, out of what the ledger holds for the instance.

What left the account of a key is in one record of its place, whichever way it went (`wPaid` and what follows it). A Solana account is `Life.escape`'s.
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
/-- What the address of an account that was not made is of; and an instance's place, what is held for it, and its name. -/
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

def wentSeeds (place : Nat) : List (E × E) := [(lit (nameAt 0), 8), (vault + lit aKey, 32), (lit place, 4)]

/-- `s` where the account's record is there: it is at the address of its place, whose four bytes are at `place`. -/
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
def escape : Stm := .all [.unless (ne (w1 ixd 1) 0) Life.escape, .unless (eq (w1 ixd 1) 0) escapeKey]

/-- The digest of an account of the System program without data (`emptyData`). -/
def emptyData : List UInt64 := [0x8d0d4daa0a22a69f, 0xd2225da9f93fa9ce, 0x2963a44310df515a, 0x6125b3c4f7c0e17f]
def unmadeLen := 105

/-- Lamports at the address of a key whose account was not made. The record there is of lamports alone, as a Solana account's that has nothing: its place is marked with those, so what was paid one way is not
paid the other. Data: how the account would ask, the opening, whether it would have a floor, its key, floor, first commitment and number, and what its kind shows. Accounts: payer (signer), vault, the
record of the places paid, the record of what left this one, whom it is paid to, System program, the instructions sysvar. -/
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
    -- Whoever gives another account for the record finds the place marked.
    put zPlaceOut (w4 (lit oKey)), .unless (ne (at_ oPaid) 0) leavePlace,
    put oSaid (at_ oPaid + at_ xAmount),
    .unless (eq (.bin .or (at_ oPaid) (.bin .xor (at_ oSaid) (at_ oLam))) 0) <| wentOut oKey (at_ oSaid),
    paysOut]

/-- The place's bit in the record of the places of the ledger with the name `oName`. -/
def leaveBelow : Stm :=
  let p := at_ xRecord
  let i : E := .bin .and (at_ zPlaceOut) 0x7ff
  let byte : E := p + .bin .rsh i 3
  let seeds : List (E × E) := [(lit (nameAt 0), 8), (lit oName, 32), (lit zPlace, 4)]
  .all [
    put zPlace (.bin .rsh (at_ zPlaceOut) 11), putName 0 "SSQESCAP",
    ifOwned p (.all [findPda seeds, isPda 351 p]) (.all [create (at_ xLander) p seeds (lit (8 + 256)), .st .b8 p aData (.lit (word "SSQESCAP"))]),
    must 352 (eq (.bin .and (.bin .rsh (w1 byte (aData + 8)) (.bin .and i 7)) 1) 0), .st .b1 byte (aData + 8) (.bin .or (w1 byte (aData + 8)) (.bin .lsh 1 (.bin .and i 7)))]

/-- An account of a key of an instance below. Its holder signs for the instance. Data, itself in the instruction or in an account: the opening of the instance's record, how many entries it had taken in,
how the account asks, the opening of its record, and what its kind shows. Accounts: payer (signer), vault, the record of what left the instance, the record of the places paid below it, whom it is paid to,
System program, the account that has what is not in the instruction, the instructions sysvar. -/
def below : Stm := .all [
  must 780 (eq (at_ countAt) 8), must 781 (le 2 ixl), isSystem 782 (acct 5),
  put xLander (acct 0), put xVault (acct 1), put oWent (acct 2), put xRecord (acct 3), put xKey (acct 4), put xFrom (acct 6), put oSys (acct 7),
  otherKey 783 key vault, otherKey 783 key went_, otherKey 783 key (at_ xRecord), apart 784 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], isFrozen vault,
  put xAt (ixd + 1), put xLeft (ixl - 1), brought, put xAt (at_ xBytes), put xLeft (at_ xLen),
  settled, .call fAccount, need 785 [eq (w8 rec_ 64) 5, eq (w8 rec_ 64) 6],
  -- The instance: where it stands, what is held for it, and its name.
  copy 32 (lit oInst) rec_, copy 32 (lit zState) rec_ 0 128, put oPort 0, .unless (eq (w8 rec_ 160) 0) <| put oPort (w8 rec_ 168),
  zero 32 (lit oZero), compress fPermute (lit oName) (lit oZero) vault 0 0 aKey, compress fPermute (lit oName) (lit oName) (lit oInst),
  put oSaid 0, wentIn oInst (.all [put oSaid (w8 went_ wPaid), .unless (eq (w8 went_ wLegs) 0) <| copy 32 (lit zState) went_ 0 wStands]),
  took, must 786 (ne (at_ xLeft) 0), put oKind (w1 (at_ xAt)), put xAt (at_ xAt + 1), put xLeft (at_ xLeft - 1), .call fAccount, account,
  put oPaid 0, .call fTakes,
  -- Out of an instance comes no more than is held for it, by every way together; and its proofs do not go on from here.
  must 787 (le (at_ oSaid) (at_ oPort)), must 787 (le (at_ xAmount) (at_ oPort - at_ oSaid)),
  put zPlaceOut (w4 (lit oKey)), leaveBelow, wentOut oInst (at_ oSaid + at_ xAmount), .st .b8 went_ wShown (w8 went_ wShown + 1),
  paysOut]

example : oInst + 32 ≤ pStack ∧ sW + 8 ≤ oWent := by decide

end SolanaLift.Vault.Out
