-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Emitted
import SolanaLift.Vault.Calls
import SolanaLift.Vault.Tokens
import SolanaLift.Vault.Stakers
import SolanaLift.Vault.OutFrozen
import SolanaLift.Vault.Trampoline

/-!
# Stripped 23-opcode non-reentrant dual-verifier `vault_node.so` (`SolanaLift.Vault.Node`)

The deployed L1 vault program (`vault_node.so`), stripped to 23 pure-`Stm` non-reentrant instructions with a clean
crossing queue (`SSQDEPST` -> `vDeposits`/`vChain`) disjoint from the zero-lamport `ANCHOR`/`SEAL` input log
(`SSQULOG1` -> `vLogSeq`/`vInputsChain`/`vConsumedLogSeq`), and dual-verifier settlement (`SSQLAST1` `[100]` + `SSQBDEC1` `[100, 1]`):

* **Zero self-CPI & zero arbitrary external CPI** (`node_only_system_or_token_cpi`, `claim_call_zero_cpi`): external
  `kCall` exits live in the standalone stateless `SolanaLift.Vault.Trampoline` (`trampoline.so`), which CPIs `CLAIM (35)`
  (`Life.claimCall`, 0 CPIs) signed by `[SSQTRAMP, vault]` and then CPIs the external target program (`acct 6 != acct 5`
  and `acct 6 != pid`).
* **Zero no-proof committee `SETTLE`, zero `opHandOff (36)`, zero `wind = 0`**: `open_` mandates `iWind != 0` and
  `iExecution != 0`; `settle` mandates a finished check (`acct 7`, `kSettled`) and refuses `vExecution == 0`.
* **Zero L1 `CLAIMS_*`, `Consent`, `Written`, `Crank`, or Samasika lottery `tipTests` / `spanF` / 20-level page-Merkle**:
  raw `u64` stake & delegation (`bond`, `unbond`, `release`), `< 150 ms` `anchor (41)` (`> 2/3` raw unmasked stake
  `2 * left < 3 * signed` over `112`-byte `SSQRTFY1` seals, `<= 27` L1 Ed25519 seats + pinned `vRosterOrQax` for
  `100..1,000+` in-circuit `QAxCert` seats), self-proving `DoubleSeal` `slash (40)` / `share (69)`, and single-tx `2.2 kB`
  `seal (84)` appending zero-lamport envelopes directly to `SSQULOG1`.
-/

namespace SolanaLift.Vault.Node
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Vault.Crossing hiding rec_ sKey

set_option autoImplicit false

/-! ## Crossing queue (`fEnqueue = 5`) and separate input-log (`SSQULOG1`) -/

/-- Appends a crossing entry (`kValue`, `kCall`, or `kAccount`) atomically to the vault's crossing queue (`SSQDEPST`):
`vDeposits`, `vResolved`, `vDeposited`, and `vChain` advance strictly for `SolanaSquaredBook` crossing entries so
`ANCHOR (41)` and `SEAL (84)` never diverge `vDeposits`/`vChain` or race in-flight committee witness seals. -/
def enqueueCrossingF : Stm :=
  let v := at_ eVault
  let r := at_ eRecord
  let d (o : Nat) : Nat := aData + o
  .all [
    isLive v,
    must 30 (ne (at_ eAmount) 0),
    allZero 31 18 (lit eTo) 32,
    put eIndex (field v vDeposits),
    must 32 (le (at_ eAmount) (.lit 0xffffffffffffffff - field v vDeposited)), put eSum (field v vDeposited + at_ eAmount),
    compress fPermute (lit eData) (lit eBack) (lit eWhat),
    link (lit eChain) (v + lit (d vChain)) (lit eIndex) (lit eAmount) (lit eTo) (lit eKind) (lit eData),
    putName 0 "SSQDEPST",
    create (at_ ePayer) r [(lit (nameAt 0), 8), (v + lit aKey, 32), (lit eIndex, 8)] (at_ eMessageLen + lit depositLen),
    .st .b8 r (d 0) (.lit (word "SSQDEPST")), .st .b8 r (d dIndex) (at_ eIndex), .st .b8 r (d dAmount) (at_ eAmount),
    copy 50 r (lit eTo) (d dTo) 0, copy 32 r (lit eChain) (d dChain) 0, .st .b8 r (d dSum) (at_ eSum),
    copy 32 r (lit eBack) (d dBack) 0, copy 32 r (at_ ePayer) (d dPayer) aKey, .st .b8 r (d dKind) (at_ eKind),
    copy 32 r (lit eData) (d dData) 0, .call fCount, .st .b8 r (d dSlot) (at_ eFrom),
    copyN (r + lit (d depositLen)) (at_ eMessage) (at_ eMessageLen),
    .st .b8 v (d vDeposits) (at_ eIndex + 1), .st .b8 v (d vResolved) (at_ eIndex + 1),
    .st .b8 v (d vDeposited) (at_ eSum), copy 32 v (lit eChain) (d vChain) 0]

def fStakerBase : Nat := fShared + Out.parts.length
def nfQuot : Nat := fStakerBase
def nfEpochs : Nat := fStakerBase + 1
def nfStaker : Nat := fStakerBase + 2
def nfWeigh : Nat := fStakerBase + 3
def nfStand : Nat := fStakerBase + 4
def nfOwed : Nat := fStakerBase + 5
def nfClear : Nat := fStakerBase + 6
def nfSpend : Nat := fStakerBase + 7
def nfEnqueueUlog : Nat := fStakerBase + 8

/-- Appends a zero-lamport `kAnchor (5)` or `kSealed (4)` entry to the vault's `SSQULOG1` input log, advancing
`vLogSeq` and `vInputsChain` (`SSQDLNK2`) without modifying `vDeposits`, `vChain`, `vDeposited`, or `vNext`. -/
def enqueueInputLogF : Stm :=
  let v := at_ eVault
  let r := at_ eRecord
  let d (o : Nat) : Nat := aData + o
  .all [
    isLive v,
    must 30 (eq (at_ eAmount) 0),
    allZero 31 18 (lit eTo) 32,
    put eIndex (field v vLogSeq),
    must 32 (ne (at_ eIndex) (.lit 0xffffffffffffffff)),
    copy 32 (lit eData) (lit eWhat),
    link (lit eChain) (v + lit (d vInputsChain)) (lit eIndex) (lit eAmount) (lit eTo) (lit eKind) (lit eData),
    putName 0 "SSQULOG1",
    create (at_ ePayer) r [(lit (nameAt 0), 8), (v + lit aKey, 32), (lit eIndex, 8)] (at_ eMessageLen + lit depositLen),
    .st .b8 r (d 0) (.lit (word "SSQULOG1")), .st .b8 r (d dIndex) (at_ eIndex), .st .b8 r (d dAmount) 0,
    copy 50 r (lit eTo) (d dTo) 0, copy 32 r (lit eChain) (d dChain) 0, .st .b8 r (d dSum) 0,
    copy 32 r (lit eBack) (d dBack) 0, copy 32 r (at_ ePayer) (d dPayer) aKey, .st .b8 r (d dKind) (at_ eKind),
    copy 32 r (lit eData) (d dData) 0, clock, .st .b8 r (d dSlot) slotNow,
    copyN (r + lit (d depositLen)) (at_ eMessage) (at_ eMessageLen),
    .st .b8 v (d vLogSeq) (at_ eIndex + 1), copy 32 v (lit eChain) (d vInputsChain) 0]

/-! ## Mandatory `wind != 0` & `execution != 0` `OPEN (32)`, unified `CLAIM (35)`, and direct `2.2 kB SEAL (84)` -/

def openChecks : Stm :=
  let bond := acct 2
  .all [
    must 500 (eq (at_ countAt) 4), must 501 (eq ixl (lit Life.openLen)), isSystem 502 (acct 3),
    -- Zero committee quorum (`epoch = 0` at `iBody`); `iBody + 8` pins optional 32-byte `vTrampoline`,
    -- `iBody + 40` pins optional 32-byte initial `vRosterOrQax`, and `iBody + 72 .. iBody + 116` are zero.
    must 504 (eq (w8 ixd Life.iBody) 0), allZero 503 44 ixd (Life.iBody + 72),
    must 505 (ne (w8 ixd Life.iLease) 0), must 506 (ne (w8 ixd Life.iMinBond) 0),
    must 507 (ne (w8 ixd Life.iWindow) 0), must 507 (le (w8 ixd Life.iWindow) (lit Life.maxWind)),
    must 524 (ne (w8 ixd Life.iGap) 0), must 524 (le (w8 ixd Life.iGap) (w8 ixd Life.iWindow)),
    -- Mandatory non-zero `wind` (`0` immortal unfreezable vaults) and mandatory non-zero `vExecution` (`0` no-proof settlements).
    must 508 (ne (w8 ixd Life.iWind) 0),
    must 509 (le (w8 ixd Life.iLease) (lit Life.maxWind)),
    must 509 (le (w8 ixd Life.iWind) (lit Life.maxWind)),
    must 509 (le (w8 ixd Life.iLease + w8 ixd Life.iWind) (lit Life.maxWind)),
    nonzero 513 32 ixd Life.iExecution,
    must 510 (le (w1 ixd (Life.iQueue + 42)) 1),
    .unless (ne (w8 ixd Life.iQueue) 0) <| allZero 511 34 ixd (Life.iQueue + 8),
    .unless (eq (w8 ixd Life.iQueue) 0) <| .all [
      must 512 (le (w8 ixd Life.iQueue) (lit Life.maxWind)), must 512 (le (w1 ixd (Life.iQueue + 40)) 32),
      must 512 (ne (w1 ixd (Life.iQueue + 41)) 0), must 512 (le (w1 ixd (Life.iQueue + 41)) (w1 ixd (Life.iQueue + 40)))],
    clock, put Life.oNow slotNow, put Life.oGenesis (w8 ixd Life.iGenesis),
    .unless (ne (at_ Life.oGenesis) 0) <| put Life.oGenesis (at_ Life.oNow),
    must 514 (ne (w8 ixd Life.iSlotLen) 0), must 514 (le (w8 ixd Life.iSlotLen) (lit Life.maxSlotLen)),
    must 523 (lt (w8 ixd Life.iUnbond) (w8 ixd Life.iSlotLen * lit Life.epochSlots)),
    must 515 (le (at_ Life.oNow) (at_ Life.oGenesis)), must 515 (le (at_ Life.oGenesis - at_ Life.oNow) (lit Life.maxWind)),
    SealedQueue.isKey 516 bond aOwner Life.tokenKey, must 517 (eq (w8 bond aLen) 165),
    same 518 32 bond ixd aData Life.iMint, same 519 32 bond (acct 1) (aData + 32) aKey,
    must 520 (eq (w4 bond (aData + 72)) 0), must 521 (eq (w1 bond (aData + 108)) 1), must 522 (eq (w4 bond (aData + 129)) 0)]

def open_ : Stm :=
  let v := acct 1
  let c (n i o : Nat) : Stm := copy n v ixd (aData + o) i
  openChecks ++ .all [
    putName 0 "SSQVAULT", create (acct 0) v [(lit (nameAt 0), 8), (acct 0 + lit aKey, 32), (ixd + lit Life.iNamespace, 32)] (lit vaultLen),
    .st .b8 v aData (.lit (word "SSQVAULT")), copy 32 v (acct 0) (aData + Life.vAuthority) aKey,
    c 32 Life.iNamespace Life.vNamespace, .st .b1 v (aData + Life.vBump) (w1 (lit bumpAt)),
    c 32 Life.iMint Life.vMint, copy 32 v (acct 2) (aData + Life.vBond) aKey,
    -- Pin optional stateless `trampoline.so` program ID at `vTrampoline` (`vCommittee + 8`) and initial `vRosterOrQax` at `vTable`.
    c 32 (Life.iBody + 8) vTrampoline, c 32 (Life.iBody + 40) vRosterOrQax, c 50 Life.iState vState,
    c 8 Life.iLease Life.vLease, c 8 Life.iUnbond Life.vUnbond, c 8 Life.iWindow vWindow,
    c 8 Life.iMinBond Life.vMinBond, c 8 Life.iWind vWindSlots,
    .st .b8 v (aData + vSettled) (at_ Life.oGenesis), .st .b8 v (aData + Life.vGenesis) (at_ Life.oGenesis),
    c 8 Life.iSlotLen Life.vSlotLen,
    c 32 Life.iExecution vExecution, c Life.queueLen Life.iQueue vKeys, c 8 Life.iGap vGap]

/-- Unified `CLAIM (35)`: 4 accounts for plain `kValue`/`kBack` exits (`Life.claim`), or 5 accounts for `kCall` exits
authorized by `[SSQTRAMP, vault]` under `vault.vTrampoline` (`Life.claimCall`, zero self-CPI). -/
def claim : Stm := .all [
  need 560 [eq (at_ countAt) 4, eq (at_ countAt) 5],
  .unless (ne (at_ countAt) 4) Life.claim,
  .unless (ne (at_ countAt) 5) Life.claimCall]

def maxDirectSealEnvelope : Nat := 2496

/-- Single-tx `2.1–2.4 kB` `SEAL (84)`: appends a zero-lamport silent GGM envelope or Hint-MLWE flow curve directly to
the vault's `SSQULOG1` input log (`vLogSeq` / `vInputsChain`), keeping `vDeposits` / `vChain` strictly for crossing entries. -/
def seal_ : Stm :=
  let signers : E := at_ countAt - 4
  .all [
    must 101 (le 5 (at_ countAt)), must 100 (lt 73 ixl), must 100 (le ixl (lit (73 + maxDirectSealEnvelope))),
    must 102 (le signers (lit SealedQueue.maxSigners)), isSystem 103 (acct 3),
    must 104 (eq (w8 ixd 1) 0),
    put SealedQueue.qVault (acct 1), isLive (at_ SealedQueue.qVault),
    put SealedQueue.qI 0, must 101 (lt (at_ SealedQueue.qI) signers),
    .loop (
      let a := w8 (lit table + .bin .lsh (at_ SealedQueue.qI + 4) 3)
      .all [signer 105 a, copy 32 (lit SealedQueue.qKeys + .bin .lsh (at_ SealedQueue.qI) 5) a 0 aKey,
        put SealedQueue.qI (at_ SealedQueue.qI + 1)]) (lt (at_ SealedQueue.qI) signers),
    putName 0 "SSQSIGN1", hash (lit (own + 32)) [(lit (nameAt 0), 8), (lit SealedQueue.qKeys, .bin .lsh signers 5)],
    putName 0 "SSQENVL1", hash (lit (own + 64)) [(lit (nameAt 0), 8), (ixd + 73, ixl - 73)],
    put ePayer (acct 0), put eVault (at_ SealedQueue.qVault), put eRecord (acct 2), put eAmount 0,
    copy 32 (lit eTo) (lit SealedQueue.qKeys), zero 18 (lit eTo) 32, copy 32 (lit eBack) ixd 0 9,
    put eKind (lit kSealed), copy 32 (lit eWhat) ixd 0 41,
    put eMessage (lit (own + 32)), put eMessageLen 64, .call nfEnqueueUlog]

/-- `DEPOSIT_CLOSE (66)`: refunds rent of a consumed crossing `SSQDEPST` (`dIndex < vInbox`) or a consumed/frozen
`SSQULOG1` record (`dIndex < vConsumedLogSeq || vFrozen == 1`) to `dPayer`. -/
def depositClose : Stm :=
  let r := at_ xRecord
  .all [
    must 555 (eq (at_ countAt) 3), must 556 (eq ixl 1), put xVault (acct 0), put xRecord (acct 1), isVault vault,
    owned 550 r, must 551 (.mk .ge (w8 r aLen) (lit depositLen)),
    need 552 [eq (w8 r aData) (.lit (word "SSQDEPST")), eq (w8 r aData) (.lit (word "SSQULOG1"))],
    .unless (ne (w8 r aData) (.lit (word "SSQDEPST"))) <| .all [
      putName 0 "SSQDEPST", findPda [(lit (nameAt 0), 8), (vault + lit aKey, 32), (r + lit (aData + dIndex), 8)], isPda 553 r,
      must 557 (lt (w8 r (aData + dIndex)) (field vault vInbox))],
    .unless (ne (w8 r aData) (.lit (word "SSQULOG1"))) <| .all [
      putName 0 "SSQULOG1", findPda [(lit (nameAt 0), 8), (vault + lit aKey, 32), (r + lit (aData + dIndex), 8)], isPda 553 r,
      need 557 [lt (w8 r (aData + dIndex)) (field vault vConsumedLogSeq), eq (w1 vault (aData + vFrozen)) 1]],
    must 559 (ne (acct 2) vault), same 558 32 (acct 2) r aKey (aData + dPayer), close r (acct 2)]

/-! ## Raw-stake accountability (`BOND 37`, `UNBOND 38`, `RELEASE 39`, `SLASH 40`, `ANCHOR 41`, `SHARE 69`) -/

section NodeStakers
open Stakers

def nQuot (n m : E) : Stm := put kNum n ++ put kUnit m ++ .call nfQuot

def nEpochsF : Stm := .all [
  clock, must 700 (lt slotNow (.lit maxSlot)), must 701 (ne (field vlt Life.vSlotLen) 0), must 701 (le (field vlt Life.vSlotLen) (lit Life.maxSlotLen)),
  put kEpochLen (field vlt Life.vSlotLen * lit Life.epochSlots), put kNext 0,
  .unless (lt slotNow (field vlt Life.vGenesis)) <| nQuot (slotNow - field vlt Life.vGenesis) (at_ kEpochLen) ++ put kNext (at_ kQuot + 1)]

def nIsStaker (a : E) : Stm := put kAcc a ++ .call nfStaker
def nWeigh (a : E) : Stm := .all [put kCounted 1, put kAcc a, .call nfWeigh]

def nStandF : Stm :=
  let h := at_ kHolder
  .all [
    stakerAt (at_ kTo), isPda 705 h, put kCounted 0,
    .unless (ne (other32 h pid aOwner 0) 0) <| .all [
      owned 706 h, shaped 706 h, must 747 (ne (w1 h aWritable) 0),
      .unless (ne (at_ kJoins) 1) <| copy 32 rec_ (at_ kTo) (sf sTo) ++ .st .b8 rec_ (sf sToSince) (w8 h (sf sSince)),
      put kCounted 1, .unless (eq (w1 h (sf sConvicted)) 0) <| put kCounted 0, .unless (eq (w8 h (sf sSince)) (w8 rec_ (sf sToSince))) <| put kCounted 0,
      .unless (eq (other32 h rec_ (sf sKey) (sf sTo)) 0) <| put kCounted 0,
      put kAcc h, .call nfWeigh, put kN (w8 h (sf sBehind)),
      .unless (ne (at_ kCounted) 1) <| .all [
        must 707 (le (at_ kWas) (at_ kN)), put kN (at_ kN - at_ kWas), must 707 (le (at_ kIs) (.lit 0xffffffffffffffff - at_ kN)), put kN (at_ kN + at_ kIs)],
      .st .b8 h (sf sBehind) (at_ kN)]]

def nStand (holder was is : E) : Stm := .all [put kHolder holder, put kTo (rec_ + lit (sf sTo)), put kJoins 0, put kWas was, put kIs is, .call nfStand]

def nClearF : Stm := .all <| (List.range 5).map fun j =>
  let (o, n) := if j = 0 then (sTo, sBonded) else (sStood + stoodLen * (j - 1), sStood + stoodLen * (j - 1) + 40)
  .unless (eq (w8 rec_ (sf n)) 0) <| .unless (eq (other32 rec_ rec_ (sf o) (sf sKey)) 0) <| .all [
    stakerAt (rec_ + lit (sf o)), put kFound 0, put kJ 0,
    .loop (.all [
      put kAt (w8 (lit table + .bin .lsh (at_ kJ) 3)), .unless (ne (other32 (at_ kAt) (lit pdaAt) aKey 0) 0) <| put kFound (at_ kAt), put kJ (at_ kJ + 1)]) (lt (at_ kJ) (at_ countAt)),
    must 708 (ne (at_ kFound) 0),
    .unless (ne (other32 (at_ kFound) pid aOwner 0) 0) <| .all [shaped 709 (at_ kFound), put kGuilty (at_ kFound), .call nfOwed, must 710 (eq (at_ kOwed) 0)]]

def nSpendF : Stm := .unless (eq (at_ kAmount) 0) <| .all [
  nQuot (at_ kAmount) 10,
  token tBurn (at_ kBonds) (at_ kMint) vlt (at_ kAmount - at_ kQuot) true,
  token tTransfer (at_ kBonds) (at_ kBounty) vlt (at_ kQuot) true]

def nodeStakerFns : List Stm := [quotF, nEpochsF, stakerF, weighF, nStandF, owedF, nClearF, nSpendF, enqueueInputLogF]

/-- Raw `u64` stake & epoch-snapshot update (`0` 20-level page-Merkle climb). -/
def rawEnter (was is : E) : Stm := .all [
  put kWas was, put kIs is,
  eachBegun (field vlt vEpochs) fun i => .all [
    put kAt (vlt + times40 i), copy 32 (at_ kAt) vlt (sf vSnaps) (sf vRosterOrQax),
    .st .b8 (at_ kAt) (sf (vSnaps + 32)) (field vlt vStaked),
    .st .b8 (vlt + .bin .lsh i 3) (sf vConvicted) 0],
  .unless (le (at_ kNext) (field vlt vEpochs)) <| .st .b8 vlt (sf vEpochs) (at_ kNext),
  must 715 (le (at_ kWas) (field vlt vStaked)),
  must 715 (le (at_ kIs) (.lit 0xffffffffffffffff - (field vlt vStaked - at_ kWas))),
  .st .b8 vlt (sf vStaked) (field vlt vStaked - at_ kWas + at_ kIs)]

def nodeBondApart : List (Nat × Nat) := pairs [0, 1, 2, 3, 4, 5, 7, 9] [2, 3, 4]

/-- `BOND (37)`: raw `u64` stake & delegation + `QAx` voter key (`iVrf`), zero 20-level page-Merkle climb. -/
def bond : Stm := .all [
  must 720 (le 10 (at_ countAt)), apart 725 nodeBondApart, must 721 (eq ixl (lit bondLen)), signer 722 (acct 0), isSystem 723 (acct 9),
  put kPayer (acct 0), put kVault (acct 1), put kRecord (acct 2), isLive vlt, isBonds 724 (acct 7),
  notOurs 719 (acct 5), notOurs 719 (acct 7),
  .call nfEpochs, put kNew 1, .unless (ne (other32 rec_ pid aOwner 0) 0) <| put kNew 0,
  .unless (ne (at_ kNew) 1) <| .all [
    must 726 (ne (w1 vlt (sf vEntries)) 1), must 726 (eq (acct 3) (acct 2)),
    must 730 (lt (w4 vlt (sf vPlaces)) (lit (2 ^ 20))), put kPlace (w4 vlt (sf vPlaces)),
    .st .b4 vlt (sf vPlaces) (at_ kPlace + 1),
    putName 0 "SSQSTAKE",
    create (acct 0) rec_ [(lit (nameAt 0), 8), (vlt + lit aKey, 32), (acct 0 + lit aKey, 32)] (lit stakerLen),
    must 726 (eq (w8 rec_ aLen) (lit stakerLen)),
    .st .b8 rec_ (sf 0) (.lit stakerTag), copy 32 rec_ (acct 0) (sf sKey) aKey, .st .b4 rec_ (sf sPlace) (at_ kPlace), .st .b8 rec_ (sf sSince) slotNow,
    copy 32 rec_ (acct 0) (sf sTo) aKey, .st .b8 rec_ (sf sToSince) slotNow, .st .b8 rec_ (sf sBegun) (at_ kNext), .st .b8 rec_ (sf sStoodBegun) (at_ kNext)],
  .unless (ne (at_ kNew) 0) <| .all [nIsStaker rec_, .call nfClear, put kPlace (w4 rec_ (sf sPlace))],
  must 727 (eq (w1 rec_ (sf sConvicted)) 0), same 728 32 rec_ (acct 0) (sf sKey) aKey,
  SealedQueue.isKey 729 (acct 6) aOwner Life.tokenKey, must 731 (eq (w8 (acct 6) aLen) 165),
  same 732 32 (acct 6) vlt aData (sf Life.vMint), must 733 (eq (w1 (acct 6) (aData + 108)) 1), otherKey 734 (acct 6) (acct 7),
  put kAmount (w8 ixd iAmount), put kLeft (w8 rec_ (sf sBonded)), nWeigh rec_, standing,
  .unless (ne (at_ kNew) 0) <| nStand (acct 3) (at_ kLeft) 0,
  copy 32 rec_ ixd (sf sVrf) iVrf, copy 32 rec_ (acct 6) (sf sPayout) aKey,
  must 735 (le (at_ kAmount) (.lit 0xffffffffffffffff - w8 rec_ (sf sBonded))), .st .b8 rec_ (sf sBonded) (w8 rec_ (sf sBonded) + at_ kAmount),
  .unless (.mk .ge (w8 rec_ (sf sBonded)) (field vlt Life.vMinBond)) <| must 736 (eq (.bin .or (at_ kNew) (.bin .or (at_ kAmount) (w8 rec_ (sf sBonded)))) 0),
  put kHolder (acct 4), put kTo (ixd + lit iTo), put kJoins 1, put kWas 0, put kIs (w8 rec_ (sf sBonded)), .call nfStand, must 737 (eq (at_ kCounted) 1),
  .unless (eq (at_ kAmount) 0) <| token tTransfer (acct 5) (acct 7) (acct 0) (at_ kAmount) false,
  rawEnter (at_ kLeft) (w8 rec_ (sf sBonded)),
  -- Update rolling `vRosterOrQax` commitment over active voter stakes.
  putName 0 "SSQROSTR", hash (vlt + lit (sf vRosterOrQax)) [(lit (nameAt 0), 8), (vlt + lit (sf vRosterOrQax), 32), (rec_ + lit (sf sKey), 32), (rec_ + lit (sf sVrf), 32), (rec_ + lit (sf sBonded), 8)]]

def nodeUnbondApart : List (Nat × Nat) := pairs [1, 2, 3] [2, 3]

/-- `UNBOND (38)`: raw `u64` unbonding without 20-level page-Merkle accounts. -/
def unbond : Stm := .all [
  must 740 (le 4 (at_ countAt)), apart 742 nodeUnbondApart, must 741 (eq ixl 9), put kVault (acct 1), put kRecord (acct 2), isVault vlt,
  nIsStaker rec_, .call nfClear, signer 743 (acct 0), same 743 32 rec_ (acct 0) (sf sKey) aKey,
  .call nfEpochs, put kAmount (w8 ixd iAmount), nWeigh rec_, standing,
  put kLeft (w8 rec_ (sf sBonded)), must 744 (ne (at_ kAmount) 0), must 744 (le (at_ kAmount) (at_ kLeft)),
  need 745 [eq (at_ kAmount) (at_ kLeft), .mk .ge (at_ kLeft - at_ kAmount) (field vlt Life.vMinBond)],
  nStand (acct 3) (at_ kLeft) (at_ kLeft - at_ kAmount),
  .st .b8 rec_ (sf sBonded) (at_ kLeft - at_ kAmount),
  must 746 (le (at_ kAmount) (.lit 0xffffffffffffffff - w8 rec_ (sf sUnbonding))), .st .b8 rec_ (sf sUnbonding) (w8 rec_ (sf sUnbonding) + at_ kAmount),
  releasedAfter, .st .b8 rec_ (sf sRelease) (at_ kUntil),
  rawEnter (at_ kLeft) (w8 rec_ (sf sBonded))]

def nodeReleaseApart : List (Nat × Nat) := pairs [0, 1, 2, 3, 4] []

/-- `RELEASE (39)`: releases unbonded tokens past `sRelease` and closes empty staker PDA without page accounts. -/
def release : Stm := .all [
  must 750 (le 6 (at_ countAt)), apart 752 nodeReleaseApart, must 751 (eq ixl 1), put kVault (acct 1), put kRecord (acct 2), isVault vlt,
  notOurs 749 (acct 3), notOurs 749 (acct 4),
  nIsStaker rec_, .call nfClear, same 753 32 rec_ (acct 0) (sf sKey) aKey, same 754 32 rec_ (acct 3) (sf sPayout) aKey, isBonds 755 (acct 4),
  put kAmount (w8 rec_ (sf sUnbonding)), must 756 (eq (w1 rec_ (sf sConvicted)) 0), need 757 [ne (at_ kAmount) 0, eq (w8 rec_ (sf sBonded)) 0],
  clock, must 758 (lt (w8 rec_ (sf sRelease)) slotNow), .st .b8 rec_ (sf sUnbonding) 0,
  .unless (eq (at_ kAmount) 0) <| token tTransfer (acct 4) (acct 3) vlt (at_ kAmount) true,
  .unless (ne (w8 rec_ (sf sBonded)) 0) <| close rec_ (acct 0)]

/-- Self-proving `DoubleSeal` check: two 112-byte `SSQRTFY1` seals signed by `rec_.sKey` with identical `(vault, log_seq)` `[0..48)`
and distinct `(inputs_root, zoda_da_root)` `[48..112)`. Honest `SignsOnce` voters never sign conflicting pairs. -/
def doubleSeal : Stm :=
  let a := said 0
  let b := said 1
  .all [
    must 810 (eq (saidLen 0) (lit anchorSealLen)), must 810 (eq (saidLen 1) (lit anchorSealLen)),
    must 811 (eq (w8 a) (.lit ratifyTag)), must 811 (eq (w8 b) (.lit ratifyTag)),
    same 812 32 a vlt 8 aKey, same 812 48 a b 0 0, differ 813 64 a b 48 48]

def nodeSlashApart : List (Nat × Nat) := pairs [0, 1, 2, 3, 4, 5] [1, 2]

/-- `SLASH (40)`: convicts a voter on a self-proving `DoubleSeal` at `(vault, log_seq)` (90% burn, 10% finder bounty). -/
def slash : Stm := .all [
  must 840 (eq (at_ countAt) 8), apart 845 nodeSlashApart, need 841 [eq ixl 2, eq ixl 10],
  put kVault (acct 0), put kRecord (acct 1), isVault vlt, nIsStaker rec_, spends 3,
  put SealedQueue.wSys (acct 7), .all (signatures 1), must 842 (eq (at_ SealedQueue.wCount) 2),
  .loop heard (lt (at_ SealedQueue.wI) (at_ SealedQueue.wCount)), .call nfEpochs,
  doubleSeal,
  put kTable 0,
  .unless (ne ixl 10) <| .all [put kEpoch (w8 ixd 2), must 803 (lt (at_ kEpoch) (at_ kNext)), put kTable 1],
  must 843 (le (w8 rec_ (sf sBonded)) (.lit 0xffffffffffffffff - w8 rec_ (sf sUnbonding))),
  put kAmount (w8 rec_ (sf sBonded) + w8 rec_ (sf sUnbonding)),
  need 844 [ne (at_ kAmount) 0, eq (at_ kTable) 1],
  .unless (ne (w1 rec_ (sf sConvicted)) 0) <| .all [
    .call nfSpend,
    put kLeft (w8 rec_ (sf sBonded)), nWeigh rec_, nStand (acct 2) (at_ kLeft) 0,
    .st .b1 rec_ (sf sConvicted) 1, .st .b8 rec_ (sf sConvictedIn) 0,
    .unless (eq (at_ kNext) 0) <| .st .b8 rec_ (sf sConvictedIn) (at_ kNext - 1),
    .st .b8 rec_ (sf sBonded) 0, .st .b8 rec_ (sf sUnbonding) 0,
    rawEnter (at_ kLeft) 0,
    put kN (field vlt vEpochs),
    .all <| (List.range 4).map fun i =>
      let e : E := .bin .and (at_ kN - lit (i + 1)) 3
      let at_e : E := vlt + .bin .lsh e 3
      let w : E := w8 (rec_ + .bin .lsh e 3) (sf sWeights)
      .unless (lt (at_ kN) (lit (i + 1))) <| .all [
        must 846 (le w (.lit 0xffffffffffffffff - w8 at_e (sf vConvicted))),
        .st .b8 at_e (sf vConvicted) (w8 at_e (sf vConvicted) + w)]],
  .unless (ne (at_ kTable) 1) <|
    let i : E := w8 rec_ (sf sConvictedIn) - at_ kEpoch
    .all [
      must 847 (le (at_ kEpoch) (w8 rec_ (sf sConvictedIn))), must 847 (lt i 4),
      must 848 (eq (.bin .and (.bin .rsh (w1 rec_ (sf sLiable)) i) 1) 0),
      must 849 (ne (w8 (rec_ + .bin .lsh (.bin .and (at_ kEpoch) 3) 3) (sf sWeights)) 0),
      .st .b1 rec_ (sf sLiable) (.bin .or (w1 rec_ (sf sLiable)) (.bin .lsh 1 i))]]

def nodeShareApart : List (Nat × Nat) := pairs [0, 1, 3, 4, 5, 6] [1, 3]

/-- `SHARE (69)`: slashes delegated stake behind a `DoubleSeal`-convicted voter (90% burn, 10% finder bounty). -/
def share : Stm := .all [
  must 850 (eq (at_ countAt) 8), apart 853 nodeShareApart, must 851 (eq ixl 1),
  put kVault (acct 0), put kRecord (acct 1), isVault vlt, spends 4, nIsStaker (acct 2), nIsStaker rec_,
  .call nfEpochs, nWeigh rec_, put kGuilty (acct 2), .call nfOwed, must 852 (ne (at_ kOwed) 0), put kAmount (at_ kOwed),
  put kLeft (w8 rec_ (sf sBonded)), put kTaken (at_ kAmount),
  .unless (le (at_ kAmount) (at_ kLeft)) <| put kTaken (at_ kLeft), put kFound (at_ kLeft - at_ kTaken),
  .call nfSpend,
  .unless (eq (at_ kFound) (at_ kLeft)) <| .all [
    nStand (acct 3) (at_ kLeft) (at_ kFound), releasedAfter,
    .unless (le (at_ kUntil) (w8 rec_ (sf sRelease))) <| .st .b8 rec_ (sf sRelease) (at_ kUntil)],
  .all <| (List.range 4).map fun i =>
    let o := sf (sStood + stoodLen * i + 40)
    .all [put kN 0, .unless (le (w8 rec_ o) (at_ kAmount)) <| put kN (w8 rec_ o - at_ kAmount), .st .b8 rec_ o (at_ kN)],
  .st .b8 rec_ (sf sBonded) (at_ kFound), .st .b8 rec_ (sf sUnbonding) (w8 rec_ (sf sUnbonding) - (at_ kAmount - (at_ kLeft - at_ kFound))),
  .unless (eq (at_ kFound) (at_ kLeft)) <| rawEnter (at_ kLeft) (at_ kFound)]

/-- One ascending-key `SSQRTFY1` voter signature in `ANCHOR (41)` (`acct (5 + wI)`). -/
def anchorSigner : Stm := .all <| sigHere ++ [
  must 764 (eq (sigWord 5) (lit anchorSealLen)),
  same 765 anchorSealLen (at_ SealedQueue.wData + sigWord 4) (lit SealedQueue.wWord),
  must 766 (lt (at_ SealedQueue.wI + 5) (at_ countAt)),
  put kRecord (w8 (lit table + .bin .lsh (at_ SealedQueue.wI + 5) 3)), nIsStaker rec_,
  same 767 32 (at_ SealedQueue.wData + sigWord 2) rec_ 0 (sf sKey),
  .unless (eq (at_ kPrev) 0) ascends, put kPrev (rec_ + lit (sf sKey)),
  weightThen, must 768 (le (at_ kWeight) (.lit 0xffffffffffffffff - at_ kSigned)),
  put kSigned (at_ kSigned + at_ kWeight)] ++ sigNext

/-- `< 150 ms` `ANCHOR (41)`: appends `(inputs_root, zoda_da_root)` to the vault's `SSQULOG1` input log under `> 2/3` raw
unmasked stake (`2 * left < 3 * signed`) over `SSQRTFY1 (8) || vault (32) || vLogSeq (8) || inputs_root (32) || zoda_da_root (32)`
without advancing or racing `vDeposits`/`vChain`. -/
def anchor : Stm := .all [
  must 780 (le 6 (at_ countAt)), must 780 (le (at_ countAt) (lit (5 + maxL1AnchorSeats))),
  must 781 (eq ixl 66), isSystem 782 (acct 3),
  put kVault (acct 1), isLive vlt,
  .call nfEpochs, must 783 (ne (at_ kNext) 0), put kTable (at_ kNext - 1), leftThen, must 788 (ne (at_ kLeft) 0),
  -- Reconstruct the exact 112-byte `SSQRTFY1` Witness Seal at `wWord` using `vLogSeq` (immune to `DEPOSIT` floods).
  put SealedQueue.wWord (.lit ratifyTag),
  copy 32 (lit (SealedQueue.wWord + 8)) vlt 0 aKey,
  put (SealedQueue.wWord + 40) (field vlt vLogSeq),
  copy 64 (lit (SealedQueue.wWord + 48)) ixd 0 2,
  put SealedQueue.wSys (acct 4), .all (signatures 1),
  must 784 (ne (at_ SealedQueue.wCount) 0), must 784 (le (at_ SealedQueue.wCount) (lit maxL1AnchorSeats)),
  must 787 (eq (at_ SealedQueue.wCount + 5) (at_ countAt)),
  put kSigned 0, put kPrev 0,
  .loop anchorSigner (lt (at_ SealedQueue.wI) (at_ SealedQueue.wCount)),
  twoThirds,
  -- Hash `(inputs_root, zoda_da_root)` under `SSQANCH1` and append `kAnchor` (`5`) to `SSQULOG1` (`vLogSeq` / `vInputsChain`).
  putName 0 anchorPayloadTag, hash (lit eWhat) [(lit (nameAt 0), 8), (ixd + 2, 64)],
  put ePayer (acct 0), put eVault vlt, put eRecord (acct 2), put eAmount 0,
  zero 50 (lit eTo), copy 32 (lit eBack) (acct 0) 0 aKey,
  put eKind (lit kAnchor), put eMessage (ixd + 2), put eMessageLen 64, .call nfEnqueueUlog,
  .st .b8 vlt (sf Life.vFinal) (field vlt Life.vFinal + 1)]

end NodeStakers

/-! ## Binary Decider `TAKE_DECIDER (100)`, `CHECK_SETTLE (50)` & Proof-Mandatory `SETTLE (34)` over `RootPublicFrame` -/

section NodeSettle
open Settle

/-- Mode discriminator in `check` (`SSQCHK04`) header word `cw 10` (`c::PROOF`):
`0` = live `LastProof` (`SSQLAST1`, `Settle.take`, `ixl == 1`),
`1` = Direct Lean sBPF Binary Decider (`SSQBDEC1`, `takeDecider`, `ixl == 2`, `ixd[1] == 1`). -/
def kCheckMode : Nat := 10
def kModeLastProof : Nat := 0
def kModeDecider : Nat := 1

def bUlogChain : Nat := 0
def bStmtTotal : Nat := 8
def bStmtExitsCount : Nat := 9
def bUlogSeq : Nat := 10

/-- `TAKE_DECIDER (100, mode = 1)`: reads the 448-byte Direct Lean sBPF Binary Decider output account `s := acct 1` (`SSQBDEC1`),
sets `cw kCheckMode = 1`, and projects its `[136..392)` Locked Root Public Frame directly onto `check` (`SSQCHK04`)'s `bw` batch slots:
- `vk = Keccak256("SSQBDEC1" || s.owner || s[8..40] || s[136..168])`
- `bUlogChain (0) <- s[344..376]` (`ulog_chain`, `SSQULOG1` Keccak tip or zero)
- `bPre (4) <- s[168..200]` (`pre_root`)
- `bStmtTotal (8) <- s[304..312]` (`exits_total_lamports`)
- `bStmtExitsCount (9) <- lo32(s[296..304])` (`exits_count`)
- `bUlogSeq (10) <- s[376..384]` (`ulog_seq`, `SSQULOG1` count consumed or zero)
- `bPost (11) <- s[200..232]` (`post_root`)
- `bInstance (15) <- s[136..168]` (`ledger_instance_id`)
- `bActs (19) <- hi32(s[296..304])` (`log_entries_consumed`)
- `bRosterOrQax (20) <- s[312..344]` (`roster_or_qax_root`)
- `bDigests (24) <- s[232..264]` (`inputs_chain`, crossing TurboSHAKE)
- `bDigests + 4 (28) <- s[264..296]` (`exits_root`, exits TurboSHAKE) -/
def takeDecider : Stm :=
  let s := acct 1
  .all [
    must 410 (eq (at_ countAt) 3), must 411 (eq ixl 2), must 411 (eq (w1 ixd 1) (lit kModeDecider)), put yCheck (acct 2),
    signer 412 (acct 0), owned 413 check, must 414 (.mk .ge (w8 s aLen) 448),
    must 415 (eq (w8 s aData) 2), same 416 32 s (acct 0) (aData + 104) aKey,
    allZero 417 56 s (aData + 136 + 8 * statementLen),
    must 418 (eq (.bin .rsh (w8 check aLen) 3) (lit checkWords)), put yI 0,
    .loop (must 419 (eq (w8 (check + at_ yI) aData) 0) ++ put yI (at_ yI + 8)) (lt (at_ yI) (lit (8 * checkWords))),
    putName 0 "SSQBDEC1",
    hash (lit yNode) [(lit (nameAt 0), 8), (s + lit aOwner, 32), (s + lit (aData + 8), 32), (s + lit (aData + 136), 32)],
    .st .b8 check (cw 0) (.lit checkTag), copy 32 check (acct 0) (cw kPayer) aKey,
    copy 32 check (lit yNode) (cw kKey), .st .b8 check (cw kPhase) (lit kDone),
    .st .b8 check (cw kCheckMode) (lit kModeDecider),
    copy 32 check s (bw bUlogChain) (aData + 344),
    copy 32 check s (bw bPre) (aData + 168),
    .st .b8 check (bw bStmtTotal) (w8 s (aData + 304)),
    .st .b8 check (bw bStmtExitsCount) (w4 s (aData + 296)),
    .st .b8 check (bw bUlogSeq) (w8 s (aData + 376)),
    copy 32 check s (bw bPost) (aData + 200),
    copy 32 check s (bw bInstance) (aData + 136),
    .st .b8 check (bw bActs) (w4 s (aData + 300)),
    copy 32 check s (bw bRosterOrQax) (aData + 312),
    copy 32 check s (bw bDigests) (aData + 232),
    copy 32 check s (bw (bDigests + 4)) (aData + 264)]

/-- Dual-verifier opcode `100` (`TAKE_CHECK` / `TAKE_DECIDER`):
- `[100]` (`ixl == 1`): live `LastProof` (`SSQLAST1`, `Settle.take`, leaves `cw kCheckMode = 0`) so live `LastProof` provers settle immediately.
- `[100, 1]` (`ixl == 2`): Direct Lean sBPF Binary Decider (`SSQBDEC1`, `takeDecider`, sets `cw kCheckMode = 1`). -/
def takeCheckOrDecider : Stm := .all [
  need 411 [eq ixl 1, eq ixl 2],
  .unless (ne ixl 1) Settle.take,
  .unless (ne ixl 2) takeDecider]

/-- Dual-verifier `CHECK_SETTLE (50)`:
- Common checks: `SSQCHK04` `kDone`, `bVault`, `bBegun == 1`, `bTold == bDigests` (`FLOWS 49`), `SSQKEYS1` against `vault.vExecution`.
- `kCheckMode == 0` (`SSQLAST1` live `LastProof`): 3 accounts, zero L1 claims (`bClaims == 0`).
- `kCheckMode == 1` (`SSQBDEC1` Binary Decider): checks `bTotal == bStmtTotal`, `bCount == bStmtExitsCount`,
  optional `bRosterOrQax == vault.vRosterOrQax` (`QAxCert`), and optional `SSQULOG1` `(bUlogChain, bUlogSeq)`
  against `(vLogSeq, vInputsChain)` (3-acct tip) or `acct 3 = SSQULOG1[bUlogSeq - 1]` (4-acct prefix). -/
def checkSettle : Stm :=
  let b (j : Nat) : E := w8 check (bw j)
  let qaxNonzero : E := .bin .or (.bin .or (b bRosterOrQax) (b (bRosterOrQax + 1))) (.bin .or (b (bRosterOrQax + 2)) (b (bRosterOrQax + 3)))
  let ulogNonzero : E := .bin .or (.bin .or (b bUlogChain) (b (bUlogChain + 1))) (.bin .or (b (bUlogChain + 2)) (b (bUlogChain + 3)))
  .all [
    need 440 [eq (at_ countAt) 3, eq (at_ countAt) 4], put yPayer (acct 0), put yVault (acct 1), put yCheck (acct 2),
    isVault (at_ yVault), opened, ofBatch, must 441 (eq (w8 check (cw kPhase)) (lit kDone)),
    must 441 (le (w8 check (cw kCheckMode)) 1),
    same 442 32 check (at_ yVault) (bw bVault) aKey, must 443 (eq (b bBegun) 1), same 444 64 check check (bw bTold) (bw bDigests),
    put yLeft (ixl - 1), must 446 (le (at_ yLeft) (lit (32 * 16))), must 446 (eq (.bin .and (at_ yLeft) 31) 0), must 447 (ne (at_ yLeft) 0),
    amongKeys, must 447 (eq (at_ yFound) 1),
    putName 0 "SSQKEYS1", hash (lit yNode) [(lit (nameAt 0), 8), (check + lit (bw bInstance), 32), (ixd + 1, at_ yLeft)],
    same 448 32 (lit yNode) (at_ yVault) 0 (aData + vExecution),
    put yFound 0,
    .unless (ne (w8 check (cw kCheckMode)) (lit kModeLastProof)) <| .all [
      must 440 (eq (at_ countAt) 3),
      must 459 (eq qaxNonzero 0),
      .unless (eq (b bOwes) 0) <| .unless (ne (b bOwes) (b bActs)) <| put yFound 1],
    .unless (ne (w8 check (cw kCheckMode)) (lit kModeDecider)) <| .all [
      must 445 (eq (b bTotal) (b bStmtTotal)), must 445 (eq (b bCount) (b bStmtExitsCount)),
      .unless (eq qaxNonzero 0) <| same 459 32 check (at_ yVault) (bw bRosterOrQax) (aData + vRosterOrQax),
      .unless (ne (b bUlogSeq) 0) <| .all [must 460 (eq ulogNonzero 0), must 462 (eq (at_ countAt) 3)],
      .unless (eq (b bUlogSeq) 0) <| .all [
        must 460 (ne ulogNonzero 0),
        must 461 (le (field (at_ yVault) vConsumedLogSeq) (b bUlogSeq)),
        must 461 (le (b bUlogSeq) (field (at_ yVault) vLogSeq)),
        .unless (ne (at_ countAt) 3) <| .all [
          must 462 (eq (b bUlogSeq) (field (at_ yVault) vLogSeq)),
          same 463 32 check (at_ yVault) (bw bUlogChain) (aData + vInputsChain)],
        .unless (ne (at_ countAt) 4) <| .all [
          owned 464 (acct 3), must 465 (.mk .ge (w8 (acct 3) aLen) (lit depositLen)),
          must 466 (eq (w8 (acct 3) aData) (.lit (word "SSQULOG1"))),
          put yKind (b bUlogSeq - 1), must 466 (eq (w8 (acct 3) (aData + dIndex)) (at_ yKind)),
          putName 0 "SSQULOG1", findPda [(lit (nameAt 0), 8), (at_ yVault + lit aKey, 32), (lit yKind, 8)],
          isPda 467 (acct 3), same 468 32 (acct 3) check (aData + dChain) (bw bUlogChain)]],
      .unless (eq (b bOwes) 0) <| .unless (ne (b bOwes) (b bActs)) <| .unless (ne qaxNonzero 0) <| .unless (ne (b bUlogSeq) 0) <| put yFound 1],
    .st .b8 check (bw bEntries) (at_ yFound), .st .b8 check (cw kPhase) (lit kSettled)]

/-- Proof-mandatory `SETTLE (34)` (dual `SSQLAST1` + `SSQBDEC1`): refuses `vExecution == 0` (`0` no-proof committee settlements),
requires 8 accounts with `acct 7` = settled check (`proved`), enforces `waitTests` (`2 Td` forced inclusion) and `takenSum`
lamport solvency, advances `vConsumedLogSeq` for `SSQBDEC1` checks with `bUlogSeq != 0`, and strips Samasika lottery `tipTests` / `spanF`. -/
def settle : Stm :=
  let v := vault
  .all [
    must 630 (eq (at_ countAt) 8), must 631 (lt (lit headerLen) ixl),
    put zProver (acct 0), put xVault (acct 1), put zRecord (acct 2), signer 632 (at_ zProver), isSystem 633 (acct 6),
    isLive v, nonzero 638 32 v (aData + vExecution),
    headerTests, ahead,
    putName 0 "SSQHEAD3", hash (lit zDigest) [(lit (nameAt 0), 8), (ixd + 1, lit headerLen)],
    putName 0 "SSQTRAIL", hash (lit zTrail) [(lit (nameAt 0), 8), (lit zTrail, 32), (lit zDigest, 32)],
    put zBatch (placeOf (w8 ixd hSeq)),
    put yCheck (acct 7), proved,
    .unless (ne (w8 check (cw kCheckMode)) (lit kModeDecider)) <| .unless (eq (w8 check (bw bUlogSeq)) 0) <| .all [
      must 645 (le (field v vConsumedLogSeq) (w8 check (bw bUlogSeq))),
      must 645 (le (w8 check (bw bUlogSeq)) (field v vLogSeq))],
    .unless (ne (w1 v (aData + vEntries)) 1) <| .all [
      must 635 (eq ixl (lit (1 + headerLen))), allZero 636 144 ixd hZoda, must 637 (eq (w8 check (bw bEntries)) 1)],
    clock, put zNow slotNow, must 621 (le (field v vSettled) (at_ zNow)), waitTests, takenSum,
    must 640 (le (at_ zTotal) (.lit 0xffffffffffffffff - field v vExited)),
    put zSum2 (field v vExited + at_ zTotal), must 641 (le (at_ zSum2) (at_ zSum)),
    must 642 (ne (w8 ixd hSeq) (.lit 0xffffffffffffffff)),
    .unless (eq (at_ zTotal) 0) <|
      let b := at_ zRecord
      .all [
        putName 0 "SSQBATCH", create (at_ zProver) b [(lit (nameAt 0), 8), (v + lit aKey, 32), (v + lit (aData + vSeq), 8)] (lit batchLen),
        .st .b8 b aData (.lit (word "SSQBATCH")), copy 32 b (lit zDigest) (sf 8), copy 32 b (lit zRoot) (sf bExits),
        copy 32 b (at_ zSettler) (sf 72), copy 32 b (at_ zProver) (sf bPayer) aKey,
        .st .b8 b (sf bLeft) (at_ zTotal)],
    copy 50 v ixd (aData + vState) hPost, copy 32 v (lit zTrail) (aData + vLastBatch), .st .b8 v (aData + vSeq) (w8 ixd hSeq + 1),
    .st .b8 v (aData + vInbox) (w8 ixd hInbox), copy 32 v ixd (aData + vInboxChain) hChain,
    .st .b8 v (aData + vTaken) (at_ zSum), .st .b8 v (aData + vExited) (at_ zSum2),
    .st .b8 v (aData + vSettled) (at_ zNow),
    .unless (ne (w8 check (cw kCheckMode)) (lit kModeDecider)) <| .unless (eq (w8 check (bw bUlogSeq)) 0) <|
      .st .b8 v (aData + vConsumedLogSeq) (w8 check (bw bUlogSeq)),
    history]

end NodeSettle

/-! ## The 23-opcode dispatch table & pure-`Stm` image -/

def handlers : List (Nat × Stm) := [
  (Life.opOpen, open_),
  (Life.opDeposit, Life.deposit),
  (Settle.opSettle, settle),
  (Life.opClaim, claim),
  (Stakers.opBond, bond),
  (Stakers.opUnbond, unbond),
  (Stakers.opRelease, release),
  (Stakers.opSlash, slash),
  (Stakers.opAnchor, anchor),
  (Settle.opCheckClose, Settle.checkClose),
  (Settle.opFlows, Settle.flows),
  (Settle.opCheckSettle, checkSettle),
  (Life.opFreeze, Life.freeze),
  (Life.opReclaim, Life.reclaim),
  (Life.opEscape, Out.escape),
  (Life.opDepositClose, depositClose),
  (Stakers.opShare, share),
  (Tokens.opSend, Tokens.send),
  (Tokens.opFetch, Tokens.fetch),
  (Life.opPost, Life.post),
  (Calls.opRead, Calls.read),
  (SealedQueue.opSeal, seal_),
  (Settle.opTakeCheck, takeCheckOrDecider)]

structure All where
  instructions : List (Nat × Stm)

def all : All := ⟨handlers⟩

def fNodeHandlers : Nat := fStakerBase + nodeStakerFns.length

def main : Stm := .all <| [accounts, must 7 (ne ixl 0), put tagAt (w1 ixd)] ++
  (handlers.zipIdx.map fun ((op, _), i) => .unless (ne (at_ tagAt) (lit op)) (.call (fNodeHandlers + i))) ++
  [need 8 (handlers.map fun (op, _) => eq (at_ tagAt) (lit op))]

def sharedParts : List Stm := [Crossing.sealedIn, Crossing.landedF, Crossing.accountF, Crossing.exitRootF, .skip, countF]

def statements : List Stm :=
  [main, roundF, permuteF fRound, absorbF fPermute, createF, enqueueCrossingF] ++
  sharedParts ++ Out.parts ++ nodeStakerFns ++ handlers.map (·.2)

example : ([main, roundF, permuteF fRound, absorbF fPermute, createF, enqueueCrossingF] ++ sharedParts).length = fShared := by decide
example : fNodeHandlers = ([main, roundF, permuteF fRound, absorbF fPermute, createF, enqueueCrossingF] ++ sharedParts ++ Out.parts ++ nodeStakerFns).length := by decide

/-- Function calls inside a statement. -/
def calls : Stm → List Nat
  | .call n => [n]
  | .seq a b | .ite _ a b => calls a ++ calls b
  | .unless _ s | .loop s _ => calls s
  | _ => []

/-- Syntactic non-reentrancy gate: every literal-address store overlapping `ixAt` writes exclusively `lit systemId`
or `lit tokenAt`, every `sysInvoke` reads `lit ixAt` (`0` self-CPI `pid`, `0` arbitrary external program CPI), and
`.raw` blocks (`roundF` Keccak) cannot invoke syscalls (`rawStep` has no syscall constructor). -/
def onlySystemOrTokenCpi : Stm → Bool
  | .skip | .refuse _ | .call _ | .raw _ => true
  | .st w a o v =>
    match a with
    | .lit p =>
      let dst := p.toNat + o
      if dst + w.bytes.toNat ≤ ixAt || ixAt + 8 ≤ dst then true
      else decide (w = .b8) && decide (dst = ixAt) && (decide (v = lit systemId) || decide (v = lit tokenAt))
    | _ => true
  | .sys name args =>
    if name == sysInvoke then decide (args[0]? = some (lit ixAt)) else true
  | .ask name _ _ => name != sysInvoke
  | .seq a b | .ite _ a b => onlySystemOrTokenCpi a && onlySystemOrTokenCpi b
  | .unless _ s | .loop s _ => onlySystemOrTokenCpi s

theorem node_opcodes_eq :
    handlers.map (·.1) =
      [32, 33, 34, 35, 37, 38, 39, 40, 41, 48, 49, 50, 60, 61, 62, 66, 69, 77, 78, 80, 82, 84, 100] := by
  decide +kernel

theorem node_opcodes_nodup : (handlers.map (·.1)).Nodup := by decide +kernel

theorem node_calls_in_bounds : (statements.all fun s => (calls s).all (· < statements.length)) = true := by decide +kernel

theorem node_only_system_or_token_cpi : statements.all onlySystemOrTokenCpi = true := by decide +kernel

def build : Except String Assembled :=
  if !(statements.all fun s => (calls s).all (· < statements.length)) then .error "a call of a function that is not there" else
  if !(handlers.map (·.1)).Nodup then .error "two instructions with one opcode" else
  if !(statements.all onlySystemOrTokenCpi) then .error "non-system/non-token CPI in vault_node.so" else
  buildOf statements

theorem node_loaded {out : Assembled} (h : build = .ok out) : Loaded out.prog statements := by
  unfold build at h
  simp only [node_calls_in_bounds, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    decide_eq_true node_opcodes_nodup, node_only_system_or_token_cpi] at h
  exact buildOf_loaded h

/-- **Machine-code soundness of `vault_node.so` (`node_accepted`)**: every accepting sBPF run evaluates `Node.main` over `Node.statements`. -/
theorem node_accepted {out : Assembled} (b : build = .ok out) {h : SyscallHandler} {S : Runtime} (hS : Answers h S)
    {vm v : VmState} (V : Entry vm) {k : Nat} (e : Accepts out.prog h k vm v) :
    main.eval S statements k 0 vm.mem = .ok v.mem :=
  accepted (node_loaded b) hS rfl V e

theorem node_taken {out : Assembled} (b : build = .ok out) {h : SyscallHandler} {S : Runtime} (hS : Answers h S)
    {vm : VmState} (V : Entry vm) {n : Nat} {g : GuestMem} (e : main.eval S statements n 0 vm.mem = .ok g) (k : Nat) :
    (∃ v, runFuel out.prog h k vm = .halt .outOfCompute v) ∨ ∃ v, Accepts out.prog h k vm v ∧ v.mem = g :=
  taken (node_loaded b) hS rfl V e k

/-! ## Concrete non-reentrancy gates over `vault_node.so` and `trampoline.so` -/

/-- Count `sysInvoke` CPI sites in a `Stm`. -/
def countInvokes : Stm → Nat
  | .sys name _ => if name == sysInvoke then 1 else 0
  | .ask name _ _ => if name == sysInvoke then 1 else 0
  | .seq a b | .ite _ a b => countInvokes a + countInvokes b
  | .unless _ s | .loop s _ => countInvokes s
  | _ => 0

/-- Neither legacy `HANDOFF (36)` nor self-CPI `TRAMPOLINE_OP (81)` exists in `vault_node.so`. -/
theorem node_opcodes_exclude_legacy :
    (!(handlers.map (·.1)).contains Invoke.opTrampoline && !(handlers.map (·.1)).contains Life.opHandOff) = true := by
  decide +kernel

/-- The `kCall` exit claim branch (`Life.claimCall`) invoked by `trampoline.so` makes zero CPIs (`0` re-entry path). -/
theorem claim_call_zero_cpi : countInvokes Life.claimCall = 0 := by decide +kernel

/-- `trampoline.so` contains exactly two CPI sites across its entire image: Phase 1 `CLAIM (35)` on `acct 5` (`vault_node.so`),
followed by Phase 2 external call on `acct 6` (`acct 6 != acct 5` and `acct 6 != pid`). -/
theorem trampoline_two_phase_cpi : Trampoline.statements.foldl (fun acc s => acc + countInvokes s) 0 = 2 := by decide +kernel

#assert_std_axioms
  node_opcodes_eq
  node_opcodes_nodup
  node_opcodes_exclude_legacy
  node_calls_in_bounds
  node_only_system_or_token_cpi
  claim_call_zero_cpi
  trampoline_two_phase_cpi
  node_loaded
  node_accepted
  node_taken

end SolanaLift.Vault.Node
