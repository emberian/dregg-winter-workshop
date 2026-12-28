-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.EscapeItemBase

/-!
# Bridged tokens out of a frozen vault

Issues `EscapeStatementV3` receipts with nonzero `(mint, decimals)` for bridged Solana tokens
(`fromL1 asset = true`, registered under `l1Key asset` in `regRoot`), which `Clean.escapeFrozen`
(`OP_ESCAPE_FROZEN`) pays via SPL Token / Token-2022 `TransferChecked`:

* `opAccountToken (32)`: whole bridged-token balance of a plain bare SVM token account (`kSelf`) or
  a keyed account (`kOneTime`, `kSigner`, `kOwner`, `kRuns`), reusing the exact same `consentFor`
  message as SOL so one-time keys never sign twice; replay id `Keccak256("SSQEACCK" || key || mint)`.
* `opBelowToken (33)`: bridged-token balance of an account in a child ledger (`1..=3` levels deep),
  counted per `(holding_ledger, mint)` via `countAssetFor`; replay id `Keccak256("SSQEBELK" || name || key || mint)`.
* `opOpenTokenNote (34)`: opens a run for a private note (`kNote`, replay id = note nullifier) or
  the goods leg of a cleared Flow order (`kLeg`, replay id = `Keccak256("SSQEPNDG" || escrow)`) of
  a shielded account whose asset is a registered bridged token (`w8 k kAsset`), reusing `items` and
  `certify` unchanged.
-/

namespace SolanaLift.Shown.EscapeItem
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Shown.Notes SolanaLift.Shown.Notes.Leaving
open SolanaLift.Vault.Crossing (xAt xLeft xFrom xBytes xLen xKey xVault xAmount brought zState zInbox rec_)

set_option autoImplicit false

def opAccountToken := 32
def opBelowToken := 33
def opOpenTokenNote := 34

/-- Per-level child asset ids saved during `belowToken` (3 * 8 bytes right after `bCountName`). -/
def bChildAssets := bCountName + 32
def bChildRegRoot := bChildAssets + 24

example : bChildRegRoot + 32 ≤ heap + 32768 := by decide

/-- Read bridged token `(bAsset, Out.oLam)` from an opened plain bare SVM token account (`tag = 2`, `emptyData`). -/
def tokenItself (regRoot key : E) : Stm := .all [
  must 1710 (eq (at_ Out.dI) 0),
  SealedQueue.isKey 1710 rec_ 32 Out.emptyData, must 1710 (eq (w8 rec_ 64) 2), allZero 1710 96 rec_ 96,
  put bAsset (w8 rec_ 80), put Out.oLam (w8 rec_ 88),
  must 1711 (ne (at_ Out.oLam) 0), must 1711 (lt (at_ Out.oLam) limit),
  copy 32 (lit Out.oKey) rec_, signer 1712 key, same 1712 32 rec_ key 0 aKey,
  resolveBridgedMint regRoot (at_ bAsset),
  must 1713 (eq (at_ xLeft) 0), put xAmount (at_ Out.oLam)]

/-- Read bridged token `(bAsset, Out.oLam)` from an opened unmade keyed account (`tag = 2`, `emptyData`,
address derived from `Unmade`), verify the mint in `regRoot`, and authorize via `Out.fTakes`. -/
def unmadeToken (regRoot : E) : Stm :=
  let by_ := at_ Out.oKind
  let u := at_ Out.oUnmade
  .all [
    must 1714 (eq (at_ Out.dI) 1), Crossing.next 1714 Out.oUnmade Out.unmadeLen,
    SealedQueue.isKey 1714 rec_ 32 Out.emptyData, must 1714 (eq (w8 rec_ 64) 2), allZero 1714 96 rec_ 96,
    must 1715 (le (w1 u) 1), .unless (ne (w1 u) 0) <| allZero 1715 32 u 33,
    need 1716 [ne by_ (lit Out.kOwner), eq (w1 u) 0],
    need 1716 [ne by_ (lit Out.kRuns), eq (w1 u) 1],
    put bAsset (w8 rec_ 80), put Out.oLam (w8 rec_ 88),
    must 1718 (ne (at_ Out.oLam) 0), must 1718 (lt (at_ Out.oLam) limit),
    copy 32 (lit Out.oKey) rec_, copy 32 (lit Out.oVk) u 0 1, copy 32 (lit Out.oCm) u 0 65, put Out.oNonce 0,
    zero 32 (lit Out.oZero), zero 32 (lit Out.oLast), put Out.oLast (w1 u + 5), put (Out.oLast + 8) (w8 u 97),
    compress fPermute (lit Out.oLeg) (lit Out.oZero) (lit Out.oVk),
    compress fPermute (lit Out.oLeg) (lit Out.oLeg) u 0 0 33,
    compress fPermute (lit Out.oLeg) (lit Out.oLeg) (lit Out.oCm),
    compress fPermute (lit Out.oLeg) (lit Out.oLeg) (lit Out.oLast),
    same 1719 32 (lit Out.oLeg) (lit Out.oKey),
    resolveBridgedMint regRoot (at_ bAsset),
    .call Out.fTakes]

/-- Read bridged token `(bAsset, Out.oLam)` from an opened keyed account (`tag = 5 | 6`, `port.a = 2`),
verify the mint in `regRoot`, and authorize via `Out.fTakes` (same `consentFor` message as SOL!). -/
def tokenKeyed (regRoot : E) : Stm :=
  let by_ := at_ Out.oKind
  .all [
    need 1715 [eq (w8 rec_ 64) 5, eq (w8 rec_ 64) 6],
    need 1716 [ne by_ (lit Out.kOwner), eq (w8 rec_ 64) 5],
    need 1716 [ne by_ (lit Out.kRuns), eq (w8 rec_ 64) 6],
    must 1717 (eq (w8 rec_ 160) 2),
    put bAsset (w8 rec_ 176), put Out.oLam (w8 rec_ 184),
    must 1718 (ne (at_ Out.oLam) 0), must 1718 (lt (at_ Out.oLam) limit),
    copy 32 (lit Out.oKey) rec_, copy 32 (lit Out.oVk) rec_ 0 32, copy 32 (lit Out.oCm) rec_ 0 128,
    resolveBridgedMint regRoot (at_ bAsset),
    .call Out.fTakes]

/-- Whole bridged-token escape for an account of the vault's ledger (made or unmade).
Data: `[32, salt(8), by(1), vault(32), root(32), inbox(8), pins(168), to(32), brought(made(1) || account_opening || unmade?(105) || mint(32) || dec(1) || reg_sibs || shows)]`.
Accounts: payer (signer), receipt, System, source buffer (or System if inline), auth account (owner signer / sysvar / consent run). -/
def accountToken : Stm :=
  let by_ := at_ Out.oKind
  let regRoot : E := at_ Crossing.zOpening + 32
  .all [
    must 1720 (eq (at_ countAt) 5), must 1720 (lt (lit dUnmade) ixl), isSystem 1721 (acct 2),
    put Out.oKind (w1 (dat dBy)), must 1722 (le by_ (lit Out.kRuns)), nonzero 1722 32 (dat dTo),
    put xFrom (acct 3), put xAt (dat dUnmade), put xLeft (ixl - lit dUnmade), brought,
    put xAt (at_ xBytes), put xLeft (at_ xLen),
    Crossing.next 1723 Out.dI 1, put Out.dI (w1 (at_ Out.dI)), must 1723 (le (at_ Out.dI) 1),
    copy 32 (lit zState) (dat dRoot) 0, put zInbox (w8 (dat dInbox)), .call Crossing.fAccount,
    put Out.oPaid 0, copy 32 (lit Out.oName) (dat dVault), put xVault (dat dVault - lit aKey),
    put xKey (dat dTo - lit aKey), put xAmount 0, zero 64 (lit Out.oVk), put Out.oSys (acct 4),
    .ite (eq by_ (lit Out.kSelf)) (tokenItself regRoot (acct 4))
      (.ite (eq (at_ Out.dI) 0) (tokenKeyed regRoot) (unmadeToken regRoot)),
    putName 1 "SSQEACCK", hash (lit bItem) [(lit (nameAt 1), 8), (lit Out.oKey, 32), (lit bMint, 32)],
    begun, becomeAsset (lit bMint) (at_ bDec) .skip]

/-- Step into child ledger `i`, recording its bridged-token asset id (`bChildAssets + 8*i`) and balance (`mostAt i`),
and saving the outermost ledger's registry root on `i = 0`. -/
def intoToken (i : Nat) : Stm :=
  let k := at_ Out.oSaid
  let up (b : E) (ob : Nat := 0) : Stm := compress fPermute (lit Out.oLeg) (lit Out.oLeg) b 0 0 ob
  .all <| [
    .call Crossing.fAccount,
    (if i = 0 then copy 32 (lit bChildRegRoot) (at_ Crossing.zOpening) 0 32 else .skip),
    need 1320 [eq (w8 rec_ 64) 5, eq (w8 rec_ 64) 6], Crossing.next 1321 Out.oSaid 72,
    zero 32 (lit Out.oLeg), put Out.oLeg 20, up k, up k 32, zero 32 (lit Out.oLast), put Out.oLast 19] ++ List.replicate 10 (up (lit Out.oLast)) ++ [
    same 1322 32 (lit Out.oLeg) rec_ 0 32,
    zero 32 (lit Out.oZero), compress fPermute (lit Out.oName) (lit Out.oZero) (lit Out.oName), compress fPermute (lit Out.oName) (lit Out.oName) rec_, copy 32 (nameAt_ i) (lit Out.oName),
    must 1730 (eq (w8 rec_ 160) 2), put (bChildAssets + 8 * i) (w8 rec_ 176), put (mostAt i) (w8 rec_ 184), must 1323 (lt (at_ (mostAt i)) limit),
    copy 32 (lit zState) rec_ 0 128, put zInbox (w8 k 64)]

/-- Whole bridged-token escape for an account `1..=3` ledgers deep.
Accounts: payer, receipt, System, source buffer, auth account, share PDA (`SSQETAKN`), per-level asset counters (`SSQECNT0` seeded with `SSQECNTK`). -/
def belowToken : Stm :=
  let by_ := at_ Out.oKind
  let deep : E := w1 (dat dDeep)
  let to (i : Nat) (s : Stm) : Stm := .unless (le deep (lit i)) s
  .all <| [
    must 1270 (le (lit (dDeep + 2)) ixl), must 1340 (ne deep 0), must 1340 (le deep (lit mostBelow)),
    must 1270 (eq (at_ countAt) (deep + 6)), isSystem 1271 (acct 2), put Out.oKind (w1 (dat dBy)),
    must 1272 (le by_ (lit Out.kRuns)), nonzero 1272 32 (dat dTo),
    put xFrom (acct 3), put xAt (dat (dDeep + 1)), put xLeft (ixl - lit (dDeep + 1)), brought,
    put xAt (at_ xBytes), put xLeft (at_ xLen),
    copy 32 (lit zState) (dat dRoot) 0, put zInbox (w8 (dat dInbox)), copy 32 (lit Out.oName) (dat dVault)] ++
    (List.range mostBelow).map (fun i => to i (intoToken i)) ++ [
    Crossing.next 1723 Out.dI 1, put Out.dI (w1 (at_ Out.dI)), must 1723 (le (at_ Out.dI) 1),
    .call Crossing.fAccount,
    put Out.oPaid 0, put xVault (lit Out.oName - lit aKey), put xKey (dat dTo - lit aKey), put xAmount 0, zero 64 (lit Out.oVk), put Out.oSys (acct 4),
    .ite (eq by_ (lit Out.kSelf)) (tokenItself (lit bChildRegRoot) (acct 4))
      (.ite (eq (at_ Out.dI) 0) (tokenKeyed (lit bChildRegRoot)) (unmadeToken (lit bChildRegRoot)))] ++
    (List.range mostBelow).map (fun i => to i (must 1731 (eq (at_ (bChildAssets + 8 * i)) (at_ bAsset)))) ++ [
    putName 1 "SSQEBELK", hash (lit bItem) [(lit (nameAt 1), 8), (lit Out.oName, 32), (lit Out.oKey, 32), (lit bMint, 32)],
    shared_ (acct 5)] ++
    (List.range mostBelow).map (fun i => .unless (eq (at_ bSeen) 1) <| to i (countAssetFor i (acct (6 + i)) (dat dVault) (dat dRoot) (lit bMint))) ++ [
    begun, becomeAsset (lit bMint) (at_ bDec) .skip]

/-- Statement of the goods leg (`goods = true`, mask `0xffffffffffffffff`) of a cleared Flow order (`PanZk.Pool.FrozenEscape.legPublics`). -/
def legStatementGoods (k clear escrow : E) (out : E) : Stm := .all [
  zero 32 (lit bZero),
  Notes.pD 0 k kPool, Notes.pD 4 (lit bZero), Notes.pW 8 (w8 k kAsset), Notes.pW 9 0, Notes.pW 10 0, Notes.pW 11 0,
  Notes.pW 12 (w1 clear), .all ((List.range 4).map fun i => Notes.pW (13 + i) (w8 clear (1 + 8 * i))), Notes.pD 17 escrow,
  Notes.pW 21 (.lit 0xffffffffffffffff), Notes.pW 22 out, Notes.pD 23 (lit qBind), Notes.pRoot 27]

/-- Begin a run for a bridged-token private note (`kNote = 1`) or cleared Flow goods leg (`kLeg = 2`)
from a shielded account whose `kAsset` is a registered bridged L1 token. Continues with standard `items` and `certify`.
Data: `[34, salt(8), kind(1), vault(32), root(32), inbox(8), pins(168), to(32), amount(8), item(32), more(33), brought(key(287) || account_opening || mint(32) || dec(1) || reg_sibs)]`.
Accounts: payer (signer), run, System, source buffer (or System if inline). -/
def openTokenNote : Stm :=
  let k := at_ bKey
  let out : E := w8 (dat dAmount)
  let more := dat dMore
  let r := rec_
  .all [
    must 1740 (eq (at_ countAt) 4), must 1740 (lt (lit (dMore + moreLen)) ixl), isSystem 1211 (acct 2), put bRun (acct 1),
    put bKind (w1 (dat dKind)), need 1212 [eq (at_ bKind) (lit kNote), eq (at_ bKind) (lit kLeg)],
    nonzero 1741 32 (dat dTo),
    put xFrom (acct 3), put xAt (dat (dMore + moreLen)), put xLeft (ixl - lit (dMore + moreLen)), brought,
    put xAt (at_ xBytes), put xLeft (at_ xLen),
    Crossing.next 1742 bKey keyLen, put qO k,
    copy 32 (lit zState) (dat dRoot) 0, put zInbox (w8 (dat dInbox)), .call Crossing.fAccount,
    need 1214 [eq (w8 r 64) 5, eq (w8 r 64) 6],
    .call fVk, same 1215 32 (lit lanes) r 0 32, must 1215 (eq (w8 k kShape) (lit startDepth)), must 1215 (eq (w8 k (kShape + 8)) (lit maxDepth)), need 1215 [eq (w1 k kTier) 1, eq (w1 k kTier) 2],
    -- The shielded account's port holds its bridged token asset `kAsset` in slot 2 (`pt.a = 2, pt.c = kAsset, pt.d = balance`).
    must 1743 (eq (w8 r 160) 2), must 1743 (eq (w8 r 176) (w8 k kAsset)), put bPort (w8 r 184),
    must 1216 (ne out 0), must 1216 (lt out limit), must 1216 (le out (at_ bPort)), nonzero 1217 32 (dat dItem),
    resolveBridgedMint (at_ Crossing.zOpening + 32) (w8 k kAsset),
    must 1213 (eq (at_ xLeft) 0),
    pins, need 1218 [eq (w8 (dat dPins) 128) 1, eq (w8 (dat dPins) 128) 2],
    framedTo (lit qScope) "solana-squared.shielded-scope/v1" [(dat dPins, 32), (r, 32)], bound (dat dTo) (dat dAmount),
    .ite (eq (at_ bKind) (lit kNote))
      (.all [zero 32 (lit bZero), put bZero (at_ bAsset), noteStatement more (dat dItem) out])
      (.all [must 1219 (lt (w1 more) 128), must 1219 (ne (w8 more 1) 0), must 1219 (ne (w8 more 9) 0), must 1219 (le (w8 more 17) 256), must 1219 (le (w8 more 25) 256),
        legStatementGoods k more (dat dItem) out]),
    putName 0 rTag, create (acct 0) nrun [(lit (nameAt 0), 8), (acct 0 + lit aKey, 32), (ixd + 1, 8)] (lit nLen),
    .st .b8 nrun aData (.lit (word rTag)), copy 32 nrun (acct 0) (nk 0) aKey, copy 32 nrun (dat dVault) (nk 1), copy 32 nrun r (nk 2) 0, copy 32 nrun (dat dTo) (nk 3), copy 32 nrun (dat dPins) (nk 4) 32,
    copy 32 nrun (lit pOut) (nk 6), copy 32 nrun (dat dItem) (nk 7), copy 32 nrun (lit bName) (nk 8), copy 32 nrun r (nk 10) 128,
    .st .b8 nrun (nw 0) (at_ bPort), .st .b8 nrun (nw 1) out, .st .b8 nrun (nw 2) (w8 (dat dPins) 128), copy 32 nrun (dat dRoot) nRoot,
    .ite (eq (at_ bKind) (lit kNote))
      (.all [copy 32 nrun (dat dPins) (nk 5) 64, copy 32 nrun (dat dPins) (nk 11) 136, copy 32 nrun more (nk 9), copy 32 nrun (dat dItem) nItem,
        copy 32 nrun (lit bMint) nClear 0, .st .b1 nrun (nClear + 32) (at_ bDec), .st .b1 nrun nTokenFlag 1,
        .st .b8 nrun (nw 7) (lit pState)])
      (.all [copy 32 nrun (dat dPins) (nk 5) 96, copy 32 nrun (dat dPins) (nk 11) 96, copy 32 nrun (lit bMint) (nk 9) 0,
        putName 1 "SSQEPNDG", hash (nrun + lit nItem) [(lit (nameAt 1), 8), (dat dItem, 32)],
        copy 33 nrun more nClear, .st .b1 nrun (nClear + 33) (at_ bDec), .st .b1 nrun nTokenFlag 2,
        .st .b8 nrun (nw 7) (lit pWaits)])]

end SolanaLift.Shown.EscapeItem
