-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.SealedQueue
import SolanaLift.Vault.Escape

/-!
# A vault's life, but for its batches

`dsig_solana_wire::bridge_vault`, `PanZk.Zkvm.SolanaSquaredBook.Boundary`: a vault is opened, takes deposits (`Acts.deposit`) and messages, pays the exits of settled batches (`Acts.claim`), and ends:
it is frozen when no batch settled in time (`Acts.freeze`), gives the deposits back that no batch took (`Acts.reclaim`) and pays the accounts of its last state (`Acts.leave`).
`Vault/Settle` settles its batches.
-/

namespace SolanaLift.Vault.Life
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Crossing

set_option autoImplicit false

def opOpen := 32
def opDeposit := 33
def opClaim := 35
def opHandOff := 36
def opFreeze := 60
def opReclaim := 61
def opEscape := 62
def opDepositClose := 66
def opPost := 80

/-! ## Fields that no other handler reads -/

def vAuthority := 8
def vNamespace := 40
def vBump := 72
def vTable := 73
def vMint := 106
def vBond := 138
def vLease := vClaimed + 8
def vGenesis := vLease + 8
def vSlotLen := vGenesis + 8
def vMinBond := vSlotLen + 8
def vUnbond := vMinBond + 8
/-- After the digests of the last batches: the tip, the least density, and further on the last certified statement. -/
def vTip := vEntries + 1 + 32 * 256
def vDensity := vTip + 38
def vFinal := vDensity + 4 + 8 + 4 * 40

/-- The most slots a vault that ends may take, lease and all, before it can be frozen. -/
def maxWind : Nat := 2 ^ 26
def maxSlotLen : Nat := 1024
/-- The slots of an epoch, and of ten sub-windows. -/
def epochSlots : Nat := 63 * 2 ^ 14
def fullDensity : Nat := 163840

/-- `x`, whose place this is, and `n` more of it, or the largest there is. -/
def addTo (x : Nat) (n : E) : Stm := .all [
  .unless (le n (.lit 0xffffffffffffffff - at_ x)) <| put x (.lit 0xffffffffffffffff - n),
  put x (at_ x + n)]

/-! ## Opening -/

/-- The instruction's data: where the parts begin. -/
def iNamespace := 1
def iMint := 33
def iState := 65
def iBody := 115
def bodyLen := 116
def iLease := iBody + bodyLen
def iUnbond := iLease + 8
def iMinBond := iLease + 16
def iWind := iLease + 24
def iExecution := iLease + 32
def iWindow := iLease + 64
def iQueue := iLease + 72
def queueLen := 43
def iGenesis := iQueue + queueLen
def iSlotLen := iGenesis + 8
def iGap := iSlotLen + 8
def openLen := iGap + 8

def oNow := own
def oGenesis := own + 8
def oDigest := own + 16

/-- The Token program. -/
def tokenKey : List UInt64 := [0x93a165d7e1f6dd06, 0xac79ebce46e1cbd9, 0x91375b5fed85b41c, 0xa900ff7e85f58c3a]

/-- Two quorums of the committee at `o` of `a` share more members than may be corrupt, or there is no committee and `none` says so. -/
def soundNumbers (r : Nat) (a : E) (o : Nat) (none : List Test) : Stm :=
  let n := w4 a (o + 104); let f := w4 a (o + 108); let q := w4 a (o + 112)
  .all [need r (le q n :: none), need r (lt (n + f) (q + q) :: none), must r (le n 64)]

/-- The committee's bytes are all zero: the word that says so. -/
def noBody (a : E) (o : Nat) : E := ((pieces bodyLen).map fun (w, i) => E.ld w a (o + i)).foldl (.bin .or) 0

/-- The root of a table of no stakes. -/
def emptyTable : List UInt64 := [0x48702fcdd710cb3c, 0x552f371519672359, 0xca8ae7925365b8e8, 0xe85ac4bd8792a0ac]

def openChecks : Stm :=
  let bond := acct 2
  .all [
    must 500 (eq (at_ countAt) 4), must 501 (eq ixl (lit openLen)), isSystem 502 (acct 3),
    -- A committee whose quorums are sound, or none: then the stakers certify.
    put oDigest (noBody ixd iBody), soundNumbers 503 ixd iBody [eq (at_ oDigest) 0], must 504 (eq (w8 ixd iBody) 0),
    must 505 (ne (w8 ixd iLease) 0), must 506 (ne (w8 ixd iMinBond) 0),
    must 507 (ne (w8 ixd iWindow) 0), must 507 (le (w8 ixd iWindow) (lit maxWind)),
    -- Without a gap whoever sends more in one slot than a window of batches takes would stop them all (`tooth_many_entries_stop_a_vault_without_gaps`).
    must 524 (ne (w8 ixd iGap) 0), must 524 (le (w8 ixd iGap) (w8 ixd iWindow)),
    -- It ends some day, and what it names is a step ledger; or it says that it does not.
    .unless (ne (w8 ixd iWind) 0) <| allZero 508 32 ixd iExecution,
    .unless (eq (w8 ixd iWind) 0) <| .all [must 509 (le (w8 ixd iLease) (lit maxWind)), must 509 (le (w8 ixd iWind) (lit maxWind)), must 509 (le (w8 ixd iLease + w8 ixd iWind) (lit maxWind))],
    -- Key holders where there is a time for them.
    must 510 (le (w1 ixd (iQueue + 42)) 1),
    .unless (ne (w8 ixd iQueue) 0) <| allZero 511 34 ixd (iQueue + 8),
    .unless (eq (w8 ixd iQueue) 0) <| .all [must 512 (le (w8 ixd iQueue) (lit maxWind)), must 512 (le (w1 ixd (iQueue + 40)) 32), must 512 (ne (w1 ixd (iQueue + 41)) 0),
      must 512 (le (w1 ixd (iQueue + 41)) (w1 ixd (iQueue + 40)))],
    -- A vault of entries alone settles on proofs, so it names what they are of.
    .unless (ne (w1 ixd (iQueue + 42)) 1) <| nonzero 513 32 ixd iExecution,
    -- The ledger's clock is this chain's. It may begin later.
    clock, put oNow slotNow, put oGenesis (w8 ixd iGenesis), .unless (ne (at_ oGenesis) 0) <| put oGenesis (at_ oNow),
    must 514 (ne (w8 ixd iSlotLen) 0), must 514 (le (w8 ixd iSlotLen) (lit maxSlotLen)),
    -- What a stake may owe for whom it stood behind is known while the accounts still say it.
    must 523 (lt (w8 ixd iUnbond) (w8 ixd iSlotLen * lit epochSlots)),
    must 515 (le (at_ oNow) (at_ oGenesis)), must 515 (le (at_ oGenesis - at_ oNow) (lit maxWind)),
    -- The stakers' bonds: a token account of the mint, the vault's alone.
    SealedQueue.isKey 516 bond aOwner tokenKey, must 517 (eq (w8 bond aLen) 165), same 518 32 bond ixd aData iMint, same 519 32 bond (acct 1) (aData + 32) aKey,
    must 520 (eq (w4 bond (aData + 72)) 0), must 521 (eq (w1 bond (aData + 108)) 1), must 522 (eq (w4 bond (aData + 129)) 0)]

/-- Data: namespace, mint, the first state, the committee (zero: the stakers certify), lease, the stakers' window, the least bond, the slots past the lease, the step ledger's name, how long an
entry may wait, the key holders, the ledger's first slot and the length of its slots, and the slots between two entries. Accounts: authority (signer), vault, the bonds' token account, System program. -/
def open_ : Stm :=
  let v := acct 1
  let c (n i o : Nat) : Stm := copy n v ixd (aData + o) i
  openChecks ++ .all [
    putName 0 "SSQVAULT", create (acct 0) v [(lit (nameAt 0), 8), (acct 0 + lit aKey, 32), (ixd + lit iNamespace, 32)] (lit vaultLen),
    .st .b8 v aData (.lit (word "SSQVAULT")), copy 32 v (acct 0) (aData + vAuthority) aKey, c 32 iNamespace vNamespace, .st .b1 v (aData + vBump) (w1 (lit bumpAt)),
    c 32 iMint vMint, copy 32 v (acct 2) (aData + vBond) aKey, c bodyLen iBody vCommittee, c 50 iState vState,
    c 8 iLease vLease, c 8 iUnbond vUnbond, c 8 iWindow vWindow, c 8 iMinBond vMinBond, c 8 iWind vWindSlots,
    .st .b8 v (aData + vSettled) (at_ oGenesis), .st .b8 v (aData + vGenesis) (at_ oGenesis), c 8 iSlotLen vSlotLen,
    -- One block, in slot 0.
    .st .b8 v (aData + vTip) 1, .st .b2 v (aData + vTip + 16) 1, .st .b4 v (aData + vDensity) (lit fullDensity),
    .all <| emptyTable.zipIdx.map fun (w, i) => .st .b8 v (aData + vTable + 8 * i) (.lit w),
    -- The first certified statement is of the first state.
    hash (lit oDigest) [(ixd + lit iState, 50)], copy 32 v (lit oDigest) (aData + vFinal + 48) 0,
    c 32 iExecution vExecution, c queueLen iQueue vKeys, c 8 iGap vGap]

/-! ## Entries -/

/-- Data: lamports, the account of the ledger, and who has them back from a frozen vault: without it, the address they are for. Accounts: payer (signer), vault, record, System program. -/
def deposit : Stm := .all [
  must 530 (eq (at_ countAt) 4), need 531 [eq ixl 59, eq ixl 91], isSystem 532 (acct 3),
  put ePayer (acct 0), put eVault (acct 1), put eRecord (acct 2), put eAmount (w8 ixd 1), copy 50 (lit eTo) ixd 0 9, copy 32 (lit eBack) ixd 0 9,
  .unless (ne ixl 91) <| copy 32 (lit eBack) ixd 0 59,
  put eKind (lit kValue), zero 32 (lit eWhat), put eMessage (lit eWhat), put eMessageLen 0, .call fEnqueue, transfer (acct 0) (acct 1) (at_ eAmount)]

def pI := own
def pAt := own + 8

/-- A message for the ledger, which its signers sign by signing this. Data: lamports for the account that pays for it, who has them back if it is not run, the message. Accounts: payer
(signer), vault, record, System program, then the message's signers in its order. -/
def post : Stm :=
  let m := ixd + 41
  .all [
    must 540 (le 4 (at_ countAt)), must 541 (lt 45 ixl), must 541 (le ixl (lit (41 + SealedQueue.maxMessage))), isSystem 542 (acct 3),
    -- How many sign, two more counts, how many keys, and the keys.
    must 543 (lt (w1 m 3) 0x80), must 543 (le (.bin .lsh (w1 m 3) 5) (ixl - 45)), must 544 (ne (w1 m) 0), must 544 (lt (w1 m) 0x80), must 545 (le (w1 m) (w1 m 3)),
    must 546 (eq (at_ countAt) (w1 m + 4)),
    put pI 4, put pAt (m + 4),
    .loop (
      let a := w8 (lit table + .bin .lsh (at_ pI) 3)
      .all [signer 547 a, same 548 32 a (at_ pAt) aKey 0, put pAt (at_ pAt + 32), put pI (at_ pI + 1)]) (lt (at_ pI) (at_ countAt)),
    begin fAbsorb "solana-squared.tx/v1", part fAbsorb m (ixl - 41), finish fPermute, copy 32 (lit eWhat) (lit lanes),
    put ePayer (acct 0), put eVault (acct 1), put eRecord (acct 2), put eAmount (w8 ixd 1), copy 32 (lit eTo) (m + 4), zero 18 (lit eTo) 32, copy 32 (lit eBack) ixd 0 9,
    put eKind (lit kCall), put eMessage m, put eMessageLen (ixl - 41), .call fEnqueue, transfer (acct 0) (acct 1) (at_ eAmount)]

/-- The record at `xRecord` is of an entry of this vault. -/
def isEntry : Stm :=
  let r := at_ xRecord
  .all [
    owned 550 r, must 551 (.mk .ge (w8 r aLen) (lit depositLen)), must 552 (eq (w8 r aData) (.lit (word "SSQDEPST"))),
    putName 0 "SSQDEPST", findPda [(lit (nameAt 0), 8), (vault + lit aKey, 32), (r + lit (aData + dIndex), 8)], isPda 553 r]

/-- The record of an entry that a batch took in goes, for who paid for it. Accounts: vault, record, who that is. -/
def depositClose : Stm := .all [
  must 555 (eq (at_ countAt) 3), must 556 (eq ixl 1), put xVault (acct 0), put xRecord (acct 1), isVault vault, isEntry,
  -- Who paid is not the vault, so that what it has is what the port says.
  must 559 (ne (acct 2) vault), must 557 (lt (w8 (at_ xRecord) (aData + dIndex)) (field vault vInbox)), same 558 32 (acct 2) (at_ xRecord) aKey (aData + dPayer), close (at_ xRecord) (acct 2)]

/-! ## Exits -/

def cKeyAt := own + 256

/-- The words of the name that an exit has which is for whoever settled its batch: 32 bytes of text, whose key nobody has. -/
def textAt (j : Nat) : UInt64 := (["SSQ exit", " to whoe", "ver sett", "led this"].map word).getD j 0
/-- The account is not at that name: who settled is paid, and an account there is nobody's. -/
def notTheName (r : Nat) (a : E) : Stm := need r <| (List.range 4).map fun j => ne (w8 a (aKey + 8 * j)) (.lit (textAt j))

def bSettler := 72

/-- What is left of a claim once it is known that the exit is of a kind that is paid so: the batch has it, for the account at `xKey` or for who settled, which is that account. Its lamports move, and with the batch's last
one its record goes. -/
def exitPaid : List Stm := [
  exitPlace, put xTo (key + lit aKey), .call fExitRoot,
  -- Not addressed to it: then to who settled, which it is.
  let e (i : Nat) : E := .bin .xor (w8 (lit xNode) (8 * i)) (w8 (at_ xBatch) (sf bExits + 8 * i))
  .unless (eq (.bin .or (.bin .or (e 0) (e 1)) (.bin .or (e 2) (e 3))) 0) <| .all [
    putText cKeyAt "SSQ exit to whoever settled this", same 566 32 key (at_ xBatch) aKey (sf bSettler), put xTo (lit cKeyAt), .call fExitRoot, same 274 32 (lit xNode) (at_ xBatch) 0 (sf bExits)],
  exitTaken, put xEmpty (at_ xLeft), debit 567 vault (at_ xAmount), credit 568 key (at_ xAmount),
  .unless (ne (at_ xEmpty) 0) <| close (at_ xBatch) (at_ xSponsor)]
where fExitRoot := 9

/-- An exit of lamports or an entry given back, to whom it is addressed; or to who settled the batch, where it is for that. Data: a claim's. Accounts: vault, batch record, whom it is paid to, who
paid for the record. -/
def claim : Stm := .all <| [
  must 560 (eq (at_ countAt) 4), must 561 (eq ixl (lit claimLen)),
  put xVault (acct 0), put xBatch (acct 1), put xKey (acct 2), put xSponsor (acct 3), otherKey 562 key vault, otherKey 563 key (at_ xBatch) ++ apart 569 [(3, 0), (3, 1)] ++ notTheName 554 key,
  need 564 [eq (w8 ixd cKind) (lit kValue), eq (w8 ixd cKind) (lit kBack)],
  -- A departure given back is landed, not paid.
  let d (i : Nat) : E := .bin .xor (w8 key (aOwner + 8 * i)) (w8 pid (8 * i))
  .unless (ne (.bin .or (.bin .or (d 0) (d 1)) (.bin .or (d 2) (d 3))) 0) <| need 565 [lt (w8 key aLen) 8, ne (w8 key aData) (.lit shellTag)]] ++ exitPaid

def trampolineTag : String := "SSQTRAMP"

/-- Derive a PDA at `pdaAt` (with bump at `bumpAt`) under an arbitrary external program address `prog`. -/
def findPdaBy (prog : E) (l : List (E × E)) : Stm :=
  slicesOf l ++ .sys sysFindPda [lit slices, lit l.length, prog, lit pdaAt, lit bumpAt]

/-- A 5-account `kCall` exit claim invoked by the vault's pinned stateless `trampoline.so` (`vTrampoline`) signing `[SSQTRAMP, vault]`.
Eliminates all self-CPI from `vault_node.so`. -/
def claimCall : Stm := .all <| [
  must 870 (eq (at_ countAt) 5), must 870 (eq ixl (lit claimLen)),
  put xVault (acct 0), put xBatch (acct 1), put xKey (acct 2), put xSponsor (acct 3),
  isVault vault, nonzero 871 32 vault (aData + vTrampoline), signer 871 (acct 4),
  putName 0 trampolineTag, findPdaBy (vault + lit (aData + vTrampoline)) [(lit (nameAt 0), 8), (vault + lit aKey, 32)],
  isPda 871 (acct 4), must 872 (eq (w8 ixd cKind) (lit kCall)),
  otherKey 873 key vault, otherKey 873 key (at_ xBatch) ++ apart 873 [(3, 0), (3, 1)] ++ notTheName 873 key] ++ exitPaid

/-! ## The committee's successor -/

open SealedQueue in
/-- The next committee, signed for by the present one: the epoch after, and the digests of the present entry and of the last batch. Data: its bytes, which instruction has the signatures,
the present roster. Accounts: vault, instructions sysvar. -/
def handOff : Stm :=
  let v := at_ wVault
  .all [
    must 570 (eq (at_ countAt) 2), must 571 (lt (lit (1 + bodyLen)) ixl), put wVault (acct 0), put wSys (acct 1), isLive v,
    must 572 (ne (field v vCommittee) (.lit 0xffffffffffffffff)), must 572 (eq (w8 ixd 1) (field v vCommittee + 1)),
    putName 0 "SSQHAND1", hash (lit wWord) [(lit (nameAt 0), 8), (v + lit aKey, 32), (v + lit (aData + vCommittee), lit bodyLen)], same 573 32 (lit wWord) ixd 0 9,
    same 574 32 ixd v 41 (aData + vLastBatch), soundNumbers 575 ixd 1 [],
    put wWord (.lit (word "SSQHAND1")), copy 32 (lit (wWord + 8)) v 0 aKey, copy bodyLen (lit (wWord + 40)) ixd 0 1,
    put wHolders (ixd + lit (2 + bodyLen)), put wN (.bin .rsh (ixl - lit (2 + bodyLen)) 5), must 576 (eq (.bin .lsh (at_ wN) 5) (ixl - lit (2 + bodyLen))),
    vouchedBy "SSQMEMB1" (1 + bodyLen) (w4 v (aData + vCommittee + 104)) (w4 v (aData + vCommittee + 112)) (aData + vCommittee + 72) (40 + bodyLen),
    copy bodyLen v ixd (aData + vCommittee) 1]

/-! ## The end -/

/-- No batch settled for the lease and the slots past it: nothing is taken in or settled any more. A time past the largest slot does not come. Accounts: vault. -/
def freeze : Stm :=
  let v := acct 0
  let most : E := .lit 0xffffffffffffffff
  .all [
    must 580 (eq (at_ countAt) 1), must 581 (eq ixl 1), isLive v, must 582 (ne (field v vWindSlots) 0),
    must 583 (le (field v vLease) (most - field v vSettled)), must 583 (le (field v vWindSlots) (most - (field v vSettled + field v vLease))),
    clock, must 583 (lt (field v vSettled + field v vLease + field v vWindSlots) slotNow),
    .st .b1 v (aData + vFrozen) 1]

/-- An entry that no batch took goes back to whom its record names, and the record to who paid for it. Accounts: vault, the record, those two. -/
def reclaim : Stm :=
  let r := at_ xRecord
  .all [
    must 590 (eq (at_ countAt) 4), must 591 (eq ixl 1), put xVault (acct 0), put xRecord (acct 1), put xKey (acct 2), put xLander (acct 3), isFrozen vault, isEntry,
    must 592 (le (field vault vInbox) (w8 r (aData + dIndex))), same 593 32 key r aKey (aData + dBack), same 594 32 (at_ xLander) r aKey (aData + dPayer),
    otherKey 595 key vault, must 599 (ne (at_ xLander) vault), must 596 (ne (w8 r (aData + dKind)) (lit kAccount)), must 597 (le (field vault vTaken) (field vault vDeposited)),
    put xAmount (w8 r (aData + dAmount)), draw vReclaimed (at_ xAmount) (field vault vDeposited - field vault vTaken), credit 598 key (at_ xAmount), close r (at_ xLander)]

/-- The least that an opening has, after the byte that says how the account asks: where others share the first digits of its place there is one more tree of 1,024 bytes for each of those (`Crossing.rise`). -/
def openingLen := 96 + 192 + 8 + 1024

/-- The digest of an account of the System program without data (`PanZk.Zkvm.SolanaSquared.Book.emptyData`). -/
def _root_.SolanaLift.Vault.Out.emptyData : List UInt64 := [0x8d0d4daa0a22a69f, 0xd2225da9f93fa9ce, 0x2963a44310df515a, 0x6125b3c4f7c0e17f]

/-- The opened record has data, or the account that is paid signs. Lamports alone may wait for a key whose account was not made (`Out.unmade`): the record there is the same, and nobody signs at that address, so they would be lost
to whoever asked first. An account with data is no such one, and may be one that cannot sign, as an associated token account. -/
def signsBare : Stm := need 614 ((Out.emptyData.zipIdx.map fun (w, i) => ne (w8 rec_ (32 + 8 * i)) (.lit w)) ++ [ne (w1 key aSigner) 0])

/-- All the lamports of an account of the last settled state, once. A Solana account of the ledger is paid at its own address, and signs where it is lamports alone. Data: 0, and the opening of its
record. Accounts: payer (signer), vault, the record that it was paid, whom it is (signer of lamports alone), System program. -/
def escape : Stm := .all [
  must 600 (eq (at_ countAt) 5), must 601 (le (lit (2 + openingLen)) ixl) ++ apart 613 [(0, 1), (0, 2), (1, 2), (0, 4), (1, 4), (2, 4), (3, 4)], must 602 (eq (w1 ixd 1) 0), isSystem 603 (acct 4),
  put xLander (acct 0), put xVault (acct 1), put xRecord (acct 2), put xKey (acct 3), otherKey 604 key vault, otherKey 605 key (at_ xRecord), isFrozen vault,
  copy 32 (lit zState) vault 0 (aData + vState), allZero 606 18 vault (aData + vState + 32), put zInbox (field vault vInbox),
  put xAt (ixd + 2), put xLeft (ixl - 2), .call fAccount, must 601 (eq (at_ xLeft) 0),
  must 607 (ne (w8 rec_ 64) 0), must 607 (le (w8 rec_ 64) 3), must 608 (ne (w8 rec_ 72) 0), must 608 (lt (w8 rec_ 72) (.lit limit)),
  -- An account that is away has its address in the bridge's hands: it is landed with its data.
  differ 609 32 key pid aOwner 0, same 610 32 key rec_ aKey 0, signsBare,
  put xAmount (w8 rec_ 72), leavePlace (key + lit aKey),
  must 611 (le (field vault vExited) (field vault vTaken)), draw vEscaped (at_ xAmount) (field vault vTaken - field vault vExited), credit 612 key (at_ xAmount)]

end SolanaLift.Vault.Life
