-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Permute

/-!
# The vault's account and its queue

Where the fields of the vault and of a deposit's record are (`dsig_solana_wire::bridge_vault`), and the two functions that every handler which takes something in goes through:

* `createF`: an account of this program at the address of some seeds. It fails where one is, so what a record says is said once;
* `enqueueF`: the vault's next entry and its record. An entry behind one that is sealed has no link in the chain until its turn (`SealedQueue`).
-/

namespace SolanaLift.Vault
open Trjitt.Sbpf SolanaLift.Asm Kit

set_option autoImplicit false

/-! ## Layouts -/

def vCommittee := 170
def vRosterOrQax := 73
def vTrampoline := vCommittee + 8
def vLogSeq := vCommittee + 40
def vInputsChain := vCommittee + 48
def vConsumedLogSeq := vCommittee + 80
def vState := vCommittee + 116
def vLastBatch := vState + 50
def vSeq := vLastBatch + 32
def vDeposits := vSeq + 8
def vChain := vDeposits + 8
def vDeposited := vChain + 32
def vInbox := vDeposited + 8
def vInboxChain := vInbox + 8
def vTaken := vInboxChain + 32
def vExited := vTaken + 8
def vClaimed := vExited + 8
def vWindSlots := vClaimed + 65
def vSettled := vWindSlots + 8
def vFrozen := vSettled + 8
def vReclaimed := vFrozen + 1
def vEscaped := vReclaimed + 8
def vExecution := vEscaped + 8
def vWindow := vExecution + 32
def vResolved := vWindow + 8
def vKeys := vResolved + 8
def vHolders := vKeys + 8
def vHoldersN := vHolders + 32
def vHoldersT := vHoldersN + 1
def vEntries := vHoldersT + 1
/-- After the fields come the digests of the last 256 settled batches, and the ledger's consensus (its tip, the least density, the stakes of
four epochs, the last certified statement, four renewals of its table, and the convicted weight in
four tables), which none of these handlers reads. Then how many slots lie between those of two entries at least, and the first that the next can be counted from (`Port.counts`). -/
def vGap := vEntries + 1 + 32 * 256 + (38 + 4 + 8 + 4 * 40 + (8 + 32 + 8 + 32 + 8) + 4 * 16 + 4 * 8)
def vNext := vGap + 8
/-- The account's size. -/
def vaultLen := vNext + 8

def dIndex := 8
def dAmount := 16
def dTo := 24
def dChain := 74
def dSum := 106
def dBack := 114
def dPayer := 146
def dKind := 178
def dData := 186
def dSlot := 218
def depositLen := 226

/-- Kinds of an entry. -/
def kValue := 0
def kCall := 1
def kAccount := 2
def kBack := 3
def kSealed := 4
def kAnchor := 5

/-! ## The functions of the program -/

def fMain := 0
def fRound := 1
def fPermute := 2
def fAbsorb := 3
def fCreate := 4
def fEnqueue := 5

/-! ## The vault -/

/-- The account is a vault of this program. -/
def isVault (v : E) : Stm := .all [
  owned 10 v, must 11 (eq (w8 v aLen) (lit vaultLen)), must 12 (eq (w8 v aData) (.lit (word "SSQVAULT")))]
def field (v : E) (o : Nat) : E := w8 v (aData + o)
def isLive (v : E) : Stm := isVault v ++ must 13 (eq (w1 v (aData + vFrozen)) 0)
def isFrozen (v : E) : Stm := isVault v ++ must 14 (eq (w1 v (aData + vFrozen)) 1)

/-! ## Constant strings -/

/-- A name of eight bytes, to hash or to seed with. `i` is one of four places. -/
def names := shared + 552
def nameAt (i : Nat) : Nat := names + 8 * i
def putName (i : Nat) (s : String) : Stm := put (nameAt i) (.lit (word s))

/-! ## An account at the address of seeds -/

def cPayer := shared + 584
def cTarget := shared + 592
def cSeeds := shared + 600
def cLen := shared + 608
def cNeed := shared + 616

/-- The seeds are the first `cSeeds` slices. The account is no one's yet, whatever lamports somebody sent it; `cPayer` pays what it lacks. -/
def createF : Stm := .all [
  -- Who pays is another, and has no data, as the System program asks of whoever gives lamports: so it is no account of this program.
  must 24 (ne (at_ cPayer) (at_ cTarget)), must 25 (eq (w8 (at_ cPayer) aLen) 0), signer 20 (at_ cPayer),
  .sys sysFindPda [lit slices, at_ cSeeds, pid, lit pdaAt, lit bumpAt],
  isPda 21 (at_ cTarget), allZero 22 32 (at_ cTarget) aOwner, must 23 (eq (w8 (at_ cTarget) aLen) 0),
  rent, put cNeed (least (at_ cLen)),
  -- What it has already is not asked for again.
  .unless (lt (w8 (at_ cTarget) aLamports) (at_ cNeed)) <| put cNeed (w8 (at_ cTarget) aLamports),
  put cNeed (at_ cNeed - w8 (at_ cTarget) aLamports),
  .st .b8 (lit slices + .bin .lsh (at_ cSeeds) 4) 0 (lit bumpAt), .st .b8 (lit slices + .bin .lsh (at_ cSeeds) 4) 8 1,
  -- `CreateAccountAllowPrefund`, whose second account is there only to pay.
  ixAccount 0 (at_ cTarget) true true, ixAccount 1 (at_ cPayer) true true,
  .st .b4 (lit ixData) 0 13, .st .b8 (lit ixData) 4 (at_ cNeed), .st .b8 (lit ixData) 12 (at_ cLen), copy 32 (lit ixData) pid 20 0,
  put cSeeds (at_ cSeeds + 1), zero 32 (lit systemId),
  put cMetas 2, .unless (ne (at_ cNeed) 0) <| put cMetas 1,
  put ixAt (lit systemId), put (ixAt + 8) (lit metasAt), put (ixAt + 16) (at_ cMetas), put (ixAt + 24) (lit ixData), put (ixAt + 32) 52,
  put signersAt (lit slices), put (signersAt + 8) (at_ cSeeds),
  .sys sysInvoke [lit ixAt, lit infosAt, at_ cMetas, lit signersAt, 1]]
where cMetas := shared + 624

def create (payer target : E) (seeds : List (E × E)) (len : E) : Stm :=
  .all [slicesOf seeds, put cPayer payer, put cTarget target, put cSeeds (lit seeds.length), put cLen len, .call fCreate]

/-! ## The queue -/

def ePayer := shared + 632
def eVault := shared + 640
def eRecord := shared + 648
def eAmount := shared + 656
/-- The account of the ledger, 50 bytes. -/
def eTo := shared + 664
/-- Who has it back, 32 bytes. -/
def eBack := shared + 720
def eKind := shared + 752
/-- What comes along: its digest, and bytes that are kept in the record. -/
def eWhat := shared + 760
def eMessage := shared + 792
def eMessageLen := shared + 800
/-- The entry's number, which is what it leaves. -/
def eIndex := shared + 808
def eSum := shared + 816
def eData := shared + 824
def eChain := shared + 856
def eResolved := shared + 888
/-- The slot its waiting is counted from, and a word for the next one's. -/
def eFrom := shared + 896
def eNext := shared + 904

/-- The words that handlers share end before those of a handler. -/
example : eNext + 8 ≤ own := by decide

/-- The hash that goes on the chain of `chain` for an entry: `deposit_link`. -/
def link (out chain index amount to kind data : E) : Stm := .all [
  putName 0 "SSQDLNK2", hash out [(lit (nameAt 0), 8), (chain, 32), (index, 8), (amount, 8), (to, 50), (kind, 8), (data, 32)]]

/-- The slot that an entry made now is counted from, at `eFrom`: this one, or the first that the vault can count its next from. And the first for the one after it (`Port.counts`). -/
def countF : Stm :=
  let v := at_ eVault
  .all [clock, put eFrom slotNow, .unless (le (field v vNext) slotNow) <| put eFrom (field v vNext),
    put eNext (at_ eFrom), .unless (le (field v vGap) (.lit 0xffffffffffffffff - at_ eFrom)) <| put eNext (.lit 0xffffffffffffffff - field v vGap),
    .st .b8 v (aData + vNext) (at_ eNext + field v vGap)]
def fCount := 11

def enqueueF : Stm :=
  let v := at_ eVault
  let r := at_ eRecord
  let d (o : Nat) : Nat := aData + o
  .all [
    isLive v,
    -- An entry of no lamports is none, and a step ledger has keys of 32 bytes: one for another could not be taken in, nor what is behind it.
    must 30 (ne (at_ eAmount) 0),
    .unless (eq (.bin .or (.bin .or (.bin .or (field v vExecution) (field v (vExecution + 8))) (.bin .or (field v (vExecution + 16)) (field v (vExecution + 24))))
      (field v vWindSlots)) 0) <| allZero 31 18 (lit eTo) 32,
    put eIndex (field v vDeposits),
    must 32 (le (at_ eAmount) (.lit 0xffffffffffffffff - field v vDeposited)), put eSum (field v vDeposited + at_ eAmount),
    put eResolved 0,
    .unless (eq (at_ eKind) (lit kSealed)) <| .all [
      compress fPermute (lit eData) (lit eBack) (lit eWhat),
      .unless (ne (field v vResolved) (at_ eIndex)) <| put eResolved 1],
    .unless (ne (at_ eKind) (lit kSealed)) <| copy 32 (lit eData) (lit eWhat),
    zero 32 (lit eChain),
    .unless (ne (at_ eResolved) 1) <|
      link (lit eChain) (v + lit (d vChain)) (lit eIndex) (lit eAmount) (lit eTo) (lit eKind) (lit eData),
    putName 0 "SSQDEPST",
    create (at_ ePayer) r [(lit (nameAt 0), 8), (v + lit aKey, 32), (lit eIndex, 8)] (at_ eMessageLen + lit depositLen),
    .st .b8 r (d 0) (.lit (word "SSQDEPST")), .st .b8 r (d dIndex) (at_ eIndex), .st .b8 r (d dAmount) (at_ eAmount),
    copy 50 r (lit eTo) (d dTo) 0, copy 32 r (lit eChain) (d dChain) 0, .st .b8 r (d dSum) (at_ eSum),
    copy 32 r (lit eBack) (d dBack) 0, copy 32 r (at_ ePayer) (d dPayer) aKey, .st .b8 r (d dKind) (at_ eKind),
    copy 32 r (lit eData) (d dData) 0, .call fCount, .st .b8 r (d dSlot) (at_ eFrom),
    copyN (r + lit (d depositLen)) (at_ eMessage) (at_ eMessageLen),
    .st .b8 v (d vDeposits) (at_ eIndex + 1), .st .b8 v (d vDeposited) (at_ eSum),
    .unless (ne (at_ eResolved) 1) <| .st .b8 v (d vResolved) (at_ eIndex + 1) ++ copy 32 v (lit eChain) (d vChain) 0]

end SolanaLift.Vault
