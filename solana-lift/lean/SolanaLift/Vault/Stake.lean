-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Clean
import SolanaLift.Vault.OutKeys

/-!
# Standalone 4-Instruction L1 Stake & Equivocation Slashing Program (`stake.so`, `SolanaLift.Vault.Stake`)

Isolates validator stake bonds completely from `vault_node.so` user custody reserves (`[1, 2, 3, 4]`):
1. `OP_BOND (1)` — Initializes `StakePool` (`136` B, `[b"SSQSTPOL", vault, mint]`) and `PoolBondAta`
   (`[b"SSQSTBND", stake_pool]`) if new, creates/updates `StakerRecord` (`184` B,
   `[b"SSQSTAKR", stake_pool, voter_ed25519]`), transfers `amount` via `TransferChecked (12)` with exact
   balance delta check `post - pre == amount`, and updates `total_active_stake` + rolling `SSQROSTR` `committee_root`.
2. `OP_UNBOND (2)` — Signed by `operator_owner`; moves `amount` (`0 < amount <= bonded_amount`, remaining `0`
   or `>= min_bond`) to `unbonding_amount`, sets `release_slot = Clock::slot + pool.unbond_slots`, and updates
   `total_active_stake` + `committee_root`.
3. `OP_WITHDRAW_STAKE (3)` — Past `Clock::slot > release_slot` with `convicted == 0`, zeroes `unbonding_amount`
   first, pays the operator or the wallet it names in bytes 1..33 of its signed instruction,
   transfers `unbonding_amount` via `TransferChecked (12)` signed by `StakePool` PDA seeds, and closes
   `StakerRecord` to `operator_owner` when `bonded_amount == 0`.
4. `OP_SLASH_EQUIVOCATION (4)` — Reads Solana's Ed25519 precompile sysvar (`Sysvar1nstructions...`), verifies
   two valid Ed25519 signatures by `voter_ed25519` on 112-byte `SSQRTFY1` messages for `pool.vault` with
   identical `(tag, vault, seq)` `[0..48)` and distinct `(inputs_root, zoda_da_root)` `[48..112)`, marks
   `convicted = 1`, zeroes `bonded_amount + unbonding_amount`, subtracts `bonded_amount` from `total_active_stake`,
   burns `90%` (`total - total / 10`) via SPL `Burn (8)` and pays `10%` (`total / 10`) finder bounty via
   `TransferChecked (12)`.
-/

namespace SolanaLift.Vault.Stake
open Trjitt Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Clean

set_option autoImplicit false

/-! ## Opcodes & Layout Constants -/

def opBond : Nat := 1
def opUnbond : Nat := 2
def opWithdrawStake : Nat := 3
def opSlashEquivocation : Nat := 4

def poolLen : Nat := 136
def stakerRecordLen : Nat := 184
def bondIxLen : Nat := 105
def unbondIxLen : Nat := 9
def withdrawToIxLen : Nat := 1 + 32
def ratifySealLen : Nat := 112
def ratifyTag : UInt64 := word "SSQRTFY1"

-- `StakePool` (136 bytes) offsets.
def pVault : Nat := 8
def pMint : Nat := 40
def pUnbondSlots : Nat := 72
def pMinBond : Nat := 80
def pTotalStake : Nat := 88
def pCommitteeRoot : Nat := 96
def pBump : Nat := 128
def pDecimals : Nat := 129

-- `StakerRecord` (184 bytes) offsets.
def srPool : Nat := 8
def srOperator : Nat := 40
def srVoter : Nat := 72
def srQaxKey : Nat := 104
def srBonded : Nat := 136
def srUnbonding : Nat := 144
def srReleaseSlot : Nat := 152
def srTeeTag : Nat := 160
def srConvicted : Nat := 176
def srBump : Nat := 177

-- Scratch heap words (`own + 2600 ..`).
def sBase : Nat := own + 2600
def sPool : Nat := sBase
def sStaker : Nat := sBase + 8
def sBondAta : Nat := sBase + 16
def sDestAta : Nat := sBase + 24
def sMint : Nat := sBase + 32
def sTokProg : Nat := sBase + 40
def sSys : Nat := sBase + 48
def sAmount : Nat := sBase + 56
def sDecimals : Nat := sBase + 64
def sNewBonded : Nat := sBase + 72
def sTotal : Nat := sBase + 80
def sBounty : Nat := sBase + 88
def sBurn : Nat := sBase + 96
def sPreBal : Nat := sBase + 104
def sPostBal : Nat := sBase + 112
def sIsNew : Nat := sBase + 120
def sSysLen : Nat := sBase + 128
def sIxOff : Nat := sBase + 136
def sAccts : Nat := sBase + 144
def sEdPtr : Nat := sBase + 152
def sEdLen : Nat := sBase + 160
def sEntry0 : Nat := sBase + 168
def sEntry1 : Nat := sBase + 176
def sMsg0 : Nat := sBase + 184
def sMsg1 : Nat := sBase + 192
def sRosterOut : Nat := sBase + 200

example : sRosterOut + 64 ≤ heap + 32768 := by decide

/-! ## Helpers -/

def pf (p : E) (o : Nat) : E := w8 p (aData + o)
def srf (sr : E) (o : Nat) : E := w8 sr (aData + o)

/-- `StakePool` PDA signing seeds (`[b"SSQSTPOL", vault, mint, bump]`). -/
def poolSeeds (p : E) : Stm :=
  let s (i : Nat) (a n : E) : Stm := .st .b8 (lit seedsAt) (16 * i) a ++ .st .b8 (lit seedsAt) (16 * i + 8) n
  .all [
    s 0 (p + lit aData) 8,
    s 1 (p + lit (aData + pVault)) 32,
    s 2 (p + lit (aData + pMint)) 32,
    s 3 (p + lit (aData + pBump)) 1]

def checkPool (r : Nat) (p : E) : Stm := .all [
  owned r p,
  must r (eq (w8 p aLen) (lit poolLen)),
  must r (eq (w8 p aData) (.lit (word "SSQSTPOL"))),
  putName 0 "SSQSTPOL",
  findPda [(lit (nameAt 0), 8), (p + lit (aData + pVault), 32), (p + lit (aData + pMint), 32)],
  isPda r p]

def checkStaker (r : Nat) (p sr : E) : Stm := .all [
  owned r sr,
  must r (eq (w8 sr aLen) (lit stakerRecordLen)),
  must r (eq (w8 sr aData) (.lit (word "SSQSTAKR"))),
  same r 32 sr p (aData + srPool) aKey,
  must r (le (w1 sr (aData + srConvicted)) 1),
  putName 0 "SSQSTAKR",
  findPda [(lit (nameAt 0), 8), (p + lit aKey, 32), (sr + lit (aData + srVoter), 32)],
  isPda r sr]

/-- Invoke `TransferChecked (12)` signed by `StakePool` PDA seeds (`poolSigned = true`) or wallet signer (`false`). -/
def poolTransferChecked (src mint dst auth amount decimals : E) (poolSigned : Bool) : Stm :=
  byTokenWhich fun key => .all [
    tokenId key,
    ixAccount 0 src true false,
    ixAccount 1 mint false false,
    ixAccount 2 dst true false,
    ixAccount 3 auth false true,
    .st .b1 (lit ixData) 0 (lit tTransferChecked),
    .st .b8 (lit ixData) 1 amount,
    .st .b1 (lit ixData) 9 decimals,
    if poolSigned then poolSeeds auth else .skip,
    invoke (lit tokenAt) 4 10 (if poolSigned then some 4 else none)]

/-- Invoke SPL `Burn (8)` signed by `StakePool` PDA seeds. -/
def poolBurn (src mint pool amount : E) : Stm :=
  byTokenWhich fun key => .all [
    tokenId key,
    ixAccount 0 src true false,
    ixAccount 1 mint true false,
    ixAccount 2 pool false true,
    .st .b1 (lit ixData) 0 (lit tBurn),
    .st .b8 (lit ixData) 1 amount,
    poolSeeds pool,
    invoke (lit tokenAt) 3 9 (some 4)]

/-- Ensure `pool_bond_ata` (`[b"SSQSTBND", stake_pool]`) exists and is owned by `stake_pool`. -/
def ensurePoolBondAta (payer p bondAta mintAcct tokProg : E) (allowCreate : Bool) : Stm :=
  let seeds : List (E × E) := [(lit (nameAt 0), 8), (p + lit aKey, 32)]
  .all [
    putName 0 "SSQSTBND",
    if allowCreate then .all [
      put cNeedInit 0,
      .unless (ne (w8 bondAta aLen) 0) <| .unless (ne (any32 bondAta aOwner) 0) <| put cNeedInit 1,
      .unless (ne (at_ cNeedInit) 1) <| .all [
        put cAccSize (lit tokenMinLen),
        .unless (ne (at_ cWhich) 2) <| .all [
          tokenId token22Key,
          ixAccount 0 mintAcct false false,
          .st .b1 (lit ixData) 0 (lit tGetAccountDataSize),
          invoke (lit tokenAt) 1 1 none,
          .ask sysGetReturnData [lit cRetBuf, 8, lit cRetProg] cRetLen,
          must 140 (eq (at_ cRetLen) 8),
          same 141 32 (lit cRetProg) tokProg 0 aKey,
          put cAccSize (at_ cRetBuf),
          must 142 (le (lit tokenMinLen) (at_ cAccSize)),
          must 142 (le (at_ cAccSize) 1024)],
        putName 0 "SSQSTBND",
        create payer bondAta seeds (at_ cAccSize),
        copy 32 bondAta tokProg aOwner aKey,
        must 143 (eq (w8 bondAta aLen) (at_ cAccSize)),
        byTokenWhich fun k => newAccount k bondAta mintAcct (p + lit aKey)]]
    else .skip,
    putName 0 "SSQSTBND",
    findPda seeds,
    isPda 144 bondAta,
    checkInitializedAta 145 bondAta tokProg (mintAcct + lit aKey) (p + lit aKey)]

/-- Update `pool.committee_root = Keccak256(b"SSQROSTR" || pool.committee_root || voter || qax || new_bonded_le8)`. -/
def updateRosterRoot (p sr : E) : Stm := .all [
  putName 0 "SSQROSTR",
  hash (lit sRosterOut) [
    (lit (nameAt 0), 8),
    (p + lit (aData + pCommitteeRoot), 32),
    (sr + lit (aData + srVoter), 32),
    (sr + lit (aData + srQaxKey), 32),
    (lit sNewBonded, 8)],
  copy 32 p (lit sRosterOut) (aData + pCommitteeRoot) 0]

/-! ## 1. `OP_BOND (1)` -/

/-- The operator signs in slot 0. A distinct voter and pool authority
    can approve the same instruction in the two trailing signer slots. -/
def approved (r : Nat) (key : E) : Stm :=
  .unless (eq (Out.unlike 32 (acct 0) key aKey 0) 0) <| .all [
    must r (le 10 (at_ countAt)),
    .ite (eq (Out.unlike 32 (acct 9) key aKey 0) 0) (signer r (acct 9))
      (.all [must r (eq (at_ countAt) 11), same r 32 (acct 10) key aKey 0, signer r (acct 10)])]

def bond : Stm :=
  let payer := acct 0
  let v := acct 1
  let p := acct 2
  let sr := acct 3
  let srcAta := acct 4
  let bondAta := acct 5
  let mintAcct := acct 6
  let tokProg := acct 7
  .all [
    must 100 (le 9 (at_ countAt)), must 100 (le (at_ countAt) 11),
    must 101 (eq ixl (lit bondIxLen)),
    signer 102 payer,
    isSystem 103 (acct 8),
    Crossing.apart 104 [(0, 2), (0, 3), (0, 5), (1, 2), (1, 3), (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5), (5, 6)],
    nonzero 105 32 mintAcct aKey,
    nonzero 106 32 ixd 25,
    identifyTokenProgram 107 tokProg,
    same 108 32 mintAcct tokProg aOwner aKey,
    must 109 (.mk .ge (w8 mintAcct aLen) (lit mintMinLen)),
    must 109 (eq (w1 mintAcct (aData + mintInitOff)) 1),
    put sDecimals (w1 mintAcct (aData + mintDecimalsOff)),
    put sAmount (w8 ixd 1),
    -- Initialize `StakePool` if new, else verify existing `StakePool`.
    put sIsNew 0,
    .unless (ne (w8 p aLen) 0) <| .unless (ne (any32 p aOwner) 0) <| put sIsNew 1,
    .ite (eq (at_ sIsNew) 1)
      (.all [
        must 138 (eq (w8 v aLen) (lit vaultV3Len)),
        must 138 (eq (w8 v aData) (.lit (word "SSQVAULT"))),
        approved 139 (v + lit (aData + v3Authority)),
        must 110 (ne (w8 ixd 9) 0),
        must 110 (le (w8 ixd 9) (lit maxWindSlots)),
        must 111 (ne (w8 ixd 17) 0),
        putName 0 "SSQSTPOL",
        create payer p [(lit (nameAt 0), 8), (v + lit aKey, 32), (mintAcct + lit aKey, 32)] (lit poolLen),
        .st .b8 p aData (.lit (word "SSQSTPOL")),
        copy 32 p v (aData + pVault) aKey,
        copy 32 p mintAcct (aData + pMint) aKey,
        .st .b8 p (aData + pUnbondSlots) (w8 ixd 9),
        .st .b8 p (aData + pMinBond) (w8 ixd 17),
        .st .b1 p (aData + pBump) (w1 (lit bumpAt)),
        .st .b1 p (aData + pDecimals) (at_ sDecimals)])
      (.all [
        must 112 (ne (w1 p aWritable) 0),
        checkPool 113 p,
        same 114 32 p v (aData + pVault) aKey,
        same 115 32 p mintAcct (aData + pMint) aKey,
        must 116 (eq (w1 p (aData + pDecimals)) (at_ sDecimals)),
        need 117 [eq (w8 ixd 9) 0, eq (w8 ixd 9) (pf p pUnbondSlots)],
        need 118 [eq (w8 ixd 17) 0, eq (w8 ixd 17) (pf p pMinBond)]]),
    -- Ensure `pool_bond_ata` (`[b"SSQSTBND", stake_pool]`) exists.
    ensurePoolBondAta payer p bondAta mintAcct tokProg true,
    -- Initialize `StakerRecord` if new, else verify existing `StakerRecord`.
    put sIsNew 0,
    .unless (ne (w8 sr aLen) 0) <| .unless (ne (any32 sr aOwner) 0) <| put sIsNew 1,
    .ite (eq (at_ sIsNew) 1)
      (.all [
        approved 140 (ixd + 25),
        putName 0 "SSQSTAKR",
        create payer sr [(lit (nameAt 0), 8), (p + lit aKey, 32), (ixd + 25, 32)] (lit stakerRecordLen),
        .st .b8 sr aData (.lit (word "SSQSTAKR")),
        copy 32 sr p (aData + srPool) aKey,
        copy 32 sr payer (aData + srOperator) aKey,
        copy 32 sr ixd (aData + srVoter) 25,
        .st .b1 sr (aData + srBump) (w1 (lit bumpAt))])
      (.all [
        must 120 (ne (w1 sr aWritable) 0),
        checkStaker 121 p sr,
        same 122 32 sr payer (aData + srOperator) aKey,
        same 123 32 sr ixd (aData + srVoter) 25,
        must 124 (eq (w1 sr (aData + srConvicted)) 0)]),
    copy 32 sr ixd (aData + srQaxKey) 57,
    copy 16 sr ixd (aData + srTeeTag) 89,
    must 125 (le (at_ sAmount) (.lit 0xffffffffffffffff - srf sr srBonded)),
    put sNewBonded (srf sr srBonded + at_ sAmount),
    must 126 (le (pf p pMinBond) (at_ sNewBonded)),
    must 127 (le (at_ sAmount) (.lit 0xffffffffffffffff - pf p pTotalStake)),
    .unless (eq (at_ sAmount) 0) <| .all [
      notOurs 128 srcAta,
      same 129 32 srcAta tokProg aOwner aKey,
      must 130 (.mk .ge (w8 srcAta aLen) (lit tokenMinLen)),
      same 131 32 srcAta mintAcct (aData + tkMint) aKey,
      put sPreBal (w8 bondAta (aData + tkAmount)),
      poolTransferChecked srcAta mintAcct bondAta payer (at_ sAmount) (at_ sDecimals) false,
      put sPostBal (w8 bondAta (aData + tkAmount)),
      must 132 (le (at_ sPreBal) (at_ sPostBal)),
      must 132 (eq (at_ sPostBal - at_ sPreBal) (at_ sAmount))],
    .st .b8 sr (aData + srBonded) (at_ sNewBonded),
    .st .b8 p (aData + pTotalStake) (pf p pTotalStake + at_ sAmount),
    updateRosterRoot p sr]

/-! ## 2. `OP_UNBOND (2)` -/

def unbond : Stm :=
  let owner := acct 0
  let p := acct 1
  let sr := acct 2
  .all [
    must 200 (eq (at_ countAt) 3),
    must 201 (eq ixl (lit unbondIxLen)),
    signer 202 owner,
    must 203 (ne (w1 p aWritable) 0),
    must 203 (ne (w1 sr aWritable) 0),
    must 204 (ne p sr),
    checkPool 205 p,
    checkStaker 206 p sr,
    must 207 (eq (w1 sr (aData + srConvicted)) 0),
    same 208 32 sr owner (aData + srOperator) aKey,
    put sAmount (w8 ixd 1),
    must 209 (ne (at_ sAmount) 0),
    must 209 (le (at_ sAmount) (srf sr srBonded)),
    put sNewBonded (srf sr srBonded - at_ sAmount),
    need 210 [eq (at_ sNewBonded) 0, le (pf p pMinBond) (at_ sNewBonded)],
    must 211 (le (at_ sAmount) (.lit 0xffffffffffffffff - srf sr srUnbonding)),
    must 212 (le (at_ sAmount) (pf p pTotalStake)),
    clock,
    must 213 (le slotNow (.lit 0xffffffffffffffff - pf p pUnbondSlots)),
    .st .b8 sr (aData + srBonded) (at_ sNewBonded),
    .st .b8 sr (aData + srUnbonding) (srf sr srUnbonding + at_ sAmount),
    .st .b8 sr (aData + srReleaseSlot) (slotNow + pf p pUnbondSlots),
    .st .b8 p (aData + pTotalStake) (pf p pTotalStake - at_ sAmount),
    updateRosterRoot p sr]

/-! ## 3. `OP_WITHDRAW_STAKE (3)` -/

def withdrawStake : Stm :=
  let owner := acct 0
  let p := acct 1
  let sr := acct 2
  let bondAta := acct 3
  let destAta := acct 4
  let mintAcct := acct 5
  let tokProg := acct 6
  .all [
    must 300 (eq (at_ countAt) 7),
    need 301 [eq ixl 1, eq ixl (lit withdrawToIxLen)],
    signer 302 owner,
    must 303 (ne (w1 owner aWritable) 0),
    must 303 (ne (w1 sr aWritable) 0),
    must 303 (ne (w1 bondAta aWritable) 0),
    must 303 (ne (w1 destAta aWritable) 0),
    Crossing.apart 304 [(0, 1), (0, 2), (1, 2), (2, 3), (2, 4), (3, 4)],
    checkPool 305 p,
    checkStaker 306 p sr,
    must 307 (eq (w1 sr (aData + srConvicted)) 0),
    same 308 32 sr owner (aData + srOperator) aKey,
    put sAmount (srf sr srUnbonding),
    must 309 (ne (at_ sAmount) 0),
    clock,
    must 310 (lt (srf sr srReleaseSlot) slotNow),
    put sDecimals (w1 p (aData + pDecimals)),
    identifyTokenProgram 311 tokProg,
    checkMintAcct 312 mintAcct tokProg (p + lit (aData + pMint)) (at_ sDecimals),
    ensurePoolBondAta owner p bondAta mintAcct tokProg false,
    -- The 1-byte instruction always returns the tokens to the operator.
    -- A different recipient requires the operator's signature over its key.
    .ite (eq ixl 1)
      (checkInitializedAta 313 destAta tokProg (p + lit (aData + pMint)) (owner + lit aKey))
      (.all [
        nonzero 316 32 ixd 1,
        checkInitializedAta 313 destAta tokProg (p + lit (aData + pMint)) (ixd + 1)]),
    -- Zero `unbonding_amount` FIRST, transfer via `TransferChecked (12)` signed by `StakePool` PDA, close if `bonded == 0`.
    .st .b8 sr (aData + srUnbonding) 0,
    put sPreBal (w8 bondAta (aData + tkAmount)),
    must 314 (le (at_ sAmount) (at_ sPreBal)),
    poolTransferChecked bondAta mintAcct destAta p (at_ sAmount) (at_ sDecimals) true,
    put sPostBal (w8 bondAta (aData + tkAmount)),
    must 315 (le (at_ sPostBal) (at_ sPreBal)),
    must 315 (eq (at_ sPreBal - at_ sPostBal) (at_ sAmount)),
    .unless (ne (srf sr srBonded) 0) <| close sr owner]

/-! ## 4. `OP_SLASH_EQUIVOCATION (4)` -/

/-- Verify two self-contained Ed25519 signatures in instruction `ixd[1]` of `Sysvar1nstructions`
by `sr.voter_ed25519` over 112-byte `SSQRTFY1` seals for `p.vault` at the same `seq` with distinct payloads. -/
def checkDoubleSealSysvar (p sr sys : E) : Stm :=
  let sysd := sys + lit aData
  let e0 (k : Nat) : E := w2 (at_ sEntry0) (2 * k)
  let e1 (k : Nat) : E := w2 (at_ sEntry1) (2 * k)
  .all [
    SealedQueue.isKey 410 sys aKey SealedQueue.instructionsKey,
    put sSysLen (w8 sys aLen),
    must 411 (le 4 (at_ sSysLen)),
    must 411 (lt (w1 ixd 1) (w2 sysd)),
    must 411 (le (2 + .bin .lsh (w2 sysd) 1) (at_ sSysLen)),
    put sIxOff (w2 (sysd + .bin .lsh (w1 ixd 1) 1) 2),
    must 412 (le (at_ sIxOff + 2) (at_ sSysLen)),
    put sAccts (w2 (sysd + at_ sIxOff)),
    must 412 (le (at_ sIxOff + 2 + at_ sAccts * 33 + 34) (at_ sSysLen)),
    put sEdPtr (sysd + at_ sIxOff + 2 + at_ sAccts * 33),
    SealedQueue.isKey 413 (at_ sEdPtr) 0 SealedQueue.ed25519Key,
    put sEdLen (w2 (at_ sEdPtr) 32),
    put sEdPtr (at_ sEdPtr + 34),
    must 414 (le (2 + 2 * 14) (at_ sEdLen)),
    must 414 (le (at_ sIxOff + 2 + at_ sAccts * 33 + 34 + at_ sEdLen) (at_ sSysLen)),
    must 415 (eq (w1 (at_ sEdPtr)) 2),
    put sEntry0 (at_ sEdPtr + 2),
    put sEntry1 (at_ sEdPtr + 16),
    -- Signature 0: in-instruction, signed by `sr.voter_ed25519`, 112 bytes.
    must 416 (eq (e0 1) 0xffff),
    must 416 (eq (e0 3) 0xffff),
    must 416 (eq (e0 6) 0xffff),
    must 417 (le (e0 2 + 32) (at_ sEdLen)),
    must 417 (eq (e0 5) (lit ratifySealLen)),
    must 417 (le (e0 4 + lit ratifySealLen) (at_ sEdLen)),
    same 418 32 (at_ sEdPtr + e0 2) sr 0 (aData + srVoter),
    -- Signature 1: in-instruction, signed by `sr.voter_ed25519`, 112 bytes.
    must 419 (eq (e1 1) 0xffff),
    must 419 (eq (e1 3) 0xffff),
    must 419 (eq (e1 6) 0xffff),
    must 420 (le (e1 2 + 32) (at_ sEdLen)),
    must 420 (eq (e1 5) (lit ratifySealLen)),
    must 420 (le (e1 4 + lit ratifySealLen) (at_ sEdLen)),
    same 421 32 (at_ sEdPtr + e1 2) sr 0 (aData + srVoter),
    -- Self-proving `DoubleSeal` check: `SSQRTFY1`, `vault == p.vault`, same `[0..48)`, distinct `[48..112)`.
    put sMsg0 (at_ sEdPtr + e0 4),
    put sMsg1 (at_ sEdPtr + e1 4),
    must 422 (eq (w8 (at_ sMsg0)) (.lit ratifyTag)),
    must 422 (eq (w8 (at_ sMsg1)) (.lit ratifyTag)),
    -- Direct seals name the vault. Batch seals use the node's SSQBATCH domain.
    .unless (eq (Out.unlike 32 (at_ sMsg0) p 8 (aData + pVault)) 0) <| .all [
      putName 0 "SSQBATCH",
      hash (lit sRosterOut) [(lit (nameAt 0), 8), (p + lit (aData + pVault), 32)],
      same 423 32 (at_ sMsg0) (lit sRosterOut) 8 0],
    same 424 48 (at_ sMsg0) (at_ sMsg1) 0 0,
    differ 425 64 (at_ sMsg0) (at_ sMsg1) 48 48]

def slashEquivocation : Stm :=
  let p := acct 0
  let sr := acct 1
  let bondAta := acct 2
  let bountyAta := acct 3
  let mintAcct := acct 4
  let tokProg := acct 5
  let sys := acct 6
  .all [
    must 400 (eq (at_ countAt) 7),
    must 401 (eq ixl 2),
    must 402 (ne (w1 p aWritable) 0),
    must 402 (ne (w1 sr aWritable) 0),
    must 402 (ne (w1 bondAta aWritable) 0),
    must 402 (ne (w1 bountyAta aWritable) 0),
    must 402 (ne (w1 mintAcct aWritable) 0),
    Crossing.apart 403 [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)],
    checkPool 404 p,
    checkStaker 405 p sr,
    must 406 (eq (w1 sr (aData + srConvicted)) 0),
    checkDoubleSealSysvar p sr sys,
    must 407 (le (srf sr srBonded) (.lit 0xffffffffffffffff - srf sr srUnbonding)),
    put sTotal (srf sr srBonded + srf sr srUnbonding),
    must 408 (ne (at_ sTotal) 0),
    must 409 (le (srf sr srBonded) (pf p pTotalStake)),
    put sDecimals (w1 p (aData + pDecimals)),
    identifyTokenProgram 430 tokProg,
    checkMintAcct 431 mintAcct tokProg (p + lit (aData + pMint)) (at_ sDecimals),
    ensurePoolBondAta p p bondAta mintAcct tokProg false,
    notOurs 432 bountyAta,
    same 433 32 bountyAta tokProg aOwner aKey,
    must 434 (.mk .ge (w8 bountyAta aLen) (lit tokenMinLen)),
    same 435 32 bountyAta mintAcct (aData + tkMint) aKey,
    must 436 (eq (w1 bountyAta (aData + tkState)) 1),
    -- Mark `convicted = 1` and zero `bonded + unbonding` FIRST, update `total_active_stake` and `committee_root`.
    .st .b1 sr (aData + srConvicted) 1,
    .st .b8 p (aData + pTotalStake) (pf p pTotalStake - srf sr srBonded),
    .st .b8 sr (aData + srBonded) 0,
    .st .b8 sr (aData + srUnbonding) 0,
    put sNewBonded 0,
    updateRosterRoot p sr,
    -- Burn `90%` (`total - total / 10`) via SPL `Burn (8)` and pay `10%` (`total / 10`) finder bounty via `TransferChecked (12)`.
    put sBounty (.bin .div (at_ sTotal) 10),
    put sBurn (at_ sTotal - at_ sBounty),
    put sPreBal (w8 bondAta (aData + tkAmount)),
    must 437 (le (at_ sTotal) (at_ sPreBal)),
    .unless (eq (at_ sBurn) 0) <| poolBurn bondAta mintAcct p (at_ sBurn),
    .unless (eq (at_ sBounty) 0) <|
      poolTransferChecked bondAta mintAcct bountyAta p (at_ sBounty) (at_ sDecimals) true,
    put sPostBal (w8 bondAta (aData + tkAmount)),
    must 438 (le (at_ sPostBal) (at_ sPreBal)),
    must 438 (eq (at_ sPreBal - at_ sPostBal) (at_ sTotal))]

/-! ## Dispatch Table, Pure-`Stm` Image & Machine-Code Soundness -/

def handlers : List (Nat × Stm) := [
  (opBond, bond),
  (opUnbond, unbond),
  (opWithdrawStake, withdrawStake),
  (opSlashEquivocation, slashEquivocation)]

structure All where
  instructions : List (Nat × Stm)

def all : All := ⟨handlers⟩

def fStakeHandlers : Nat := 5

def main : Stm := .all <| [accounts, must 7 (ne ixl 0), put tagAt (w1 ixd)] ++
  (handlers.zipIdx.map fun ((op, _), i) => .unless (ne (at_ tagAt) (lit op)) (.call (fStakeHandlers + i))) ++
  [need 8 (handlers.map fun (op, _) => eq (at_ tagAt) (lit op))]

def statements : List Stm :=
  [main, roundF, permuteF fRound, absorbF fPermute, createF] ++ handlers.map (·.2)

example : [main, roundF, permuteF fRound, absorbF fPermute, createF].length = fStakeHandlers := by decide

def outsideOnly (s : Stm) : Bool := (s.only Clean.outside (List.range statements.length).contains []).isSome

theorem stake_opcodes_eq : handlers.map (·.1) = [1, 2, 3, 4] := by decide +kernel

theorem stake_opcodes_nodup : (handlers.map (·.1)).Nodup := by decide +kernel

theorem stake_calls_in_bounds : (statements.all fun s => (Clean.calls s).all (· < statements.length)) = true := by decide +kernel

theorem stake_only_system_or_token_cpi : statements.all outsideOnly = true := by decide +kernel

def build : Except String Assembled :=
  if !(statements.all fun s => (Clean.calls s).all (· < statements.length)) then .error "a call of a function that is not there" else
  if !(handlers.map (·.1)).Nodup then .error "two instructions with one opcode" else
  if !(statements.all outsideOnly) then .error "non-system/non-token CPI in stake.so" else
  buildOf statements

theorem stake_loaded {out : Assembled} (h : build = .ok out) : Loaded out.prog statements := by
  unfold build at h
  simp only [stake_calls_in_bounds, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
    decide_eq_true stake_opcodes_nodup, stake_only_system_or_token_cpi] at h
  exact buildOf_loaded h

/-- **Machine-code soundness of `stake.so` (`stake_accepted`)**: every accepting sBPF run evaluates `Stake.main` over `Stake.statements`. -/
theorem stake_accepted {out : Assembled} (b : build = .ok out) {h : SyscallHandler} {S : Runtime} (hS : Answers h S)
    {vm v : VmState} (V : Entry vm) {k : Nat} (e : Accepts out.prog h k vm v) :
    main.eval S statements k 0 vm.mem = .ok v.mem :=
  accepted (stake_loaded b) hS rfl V e

theorem stake_taken {out : Assembled} (b : build = .ok out) {h : SyscallHandler} {S : Runtime} (hS : Answers h S)
    {vm : VmState} (V : Entry vm) {n : Nat} {g : GuestMem} (e : main.eval S statements n 0 vm.mem = .ok g) (k : Nat) :
    (∃ v, runFuel out.prog h k vm = .halt .outOfCompute v) ∨ ∃ v, Accepts out.prog h k vm v ∧ v.mem = g :=
  taken (stake_loaded b) hS rfl V e k

#assert_std_axioms
  stake_opcodes_eq
  stake_opcodes_nodup
  stake_calls_in_bounds
  stake_only_system_or_token_cpi
  stake_loaded
  stake_accepted
  stake_taken

end SolanaLift.Vault.Stake
