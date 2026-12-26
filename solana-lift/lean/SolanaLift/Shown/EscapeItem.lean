-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.NoteOut
import SolanaLift.Vault.Emitted
import SolanaLift.Vault.Clean

/-!
# What leaves a frozen vault beside its verifier

`SolanaLift.Vault.Clean.escapeFrozen` pays an item of a frozen ledger once, on a receipt whose program and circuit the vault pinned when it was made (`escape_vk_hash`). This is that program. It says of a state
root that an account of private notes has the item, and never sees a vault: the vault compares the root and its own address with the receipt's words.

An account of the ledger is one item, or it holds for others and is a pot of them, and its record says which (`PanZk.Zkvm.FrozenVaultItems`). Of an account of private notes
(`PanZk.Zkvm.ShieldedFlowFrozenExit`):

* **A note** that no settled leg spent, under its nullifier (`PanZk.Pool.FrozenEscape.noteCircuit`). Its root is one that the state keeps, and its nullifier is in none of the blocks of the ladder.
* **The money of an escrow that waits**: a batch cleared an order of the flow curve and its owner has not settled it. The escrow and what it cleared at are a leaf of the tree of those that wait
  (`shielded_note::pending_growing`), and its owner's key opens the leg (`PanZk.Pool.FrozenEscape.legCircuit`). Its id is Keccak-256 of `SSQEPNDM` and the escrow. The other leg is the account's own token, which no vault
  holds: there is no receipt for it.

Any other account is one item, all of it, and the account of notes is none of these (`account_`):

* **A Solana account without data** leaves for where its key says, and its key signs the transaction: the address of a program may do that too, by a call.
* **An account of a key** leaves by what the ledger asks of a leg of it (`SolanaLift.Vault.Out`): the last of its one-time keys, the Ed25519 key, the owner of its program. **What waits at the address of such an account that nobody
  made** leaves as the account would have, under the same id.
* **A treasury, and an account under a book's key,** leave by steps (`step`). Each is an update of the circuit that the owner signs, or a finished last proof under the account's own key, and goes on from the one before. The vault has one id for
  the account and keeps no count, so the run is the count, and the holder says which step is the last: without that whoever copies the first step could use the id up for a part.
* **The account of a Solana program that came down** goes to its own address, whoever asks. Its id is the digest that the ledger has of it, which is the one that `crossing.so` asks for (`SolanaLift.Vault.CleanCrossing.escape`).

**An account of a ledger below** leaves too (`below`), by what its kind asks above, for the ledger that it is in. Its lamports are of one account of the vault's ledger, whose key is shown to be of a ledger inside it, so that account is no
item itself. The vault does not count what it pays out of one account. This program is the one that writes its receipts, so it counts them (`counted`): what there are receipts for of a holding account is never more than it has.

What else has a record is refused: a program's account that was made in the ledger, whose address says nothing of whose it is; a token account; and an account under any other key, which holds for others.

The proof of what is private is a slab proof that the verifier's program checks, as it does every spend. What is public is opened here: the state root to the account's record, its key, the notes' state, and then
the blocks or the path. That is more hashing than one transaction has units for, so it is a run, an account of its own, which `certify` makes into the receipt.

**What a vault pins** is the program and one name (`pins`): the ledger's instance, by which nullifiers are scoped, the verifier's program, the digests that it seals the two circuits under, and the least tier. Whoever opens a run
shows them, and a receipt that has other ones has another name.
-/

namespace SolanaLift.Shown.EscapeItem
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Shown.Notes SolanaLift.Shown.Notes.Leaving
open SolanaLift.Vault.Crossing (xAt xLeft xFrom xBytes xLen xKey xVault xAmount brought zState zInbox)

set_option autoImplicit false

/-- The opcodes. To close is 2, with the accounts that a last proof's program takes for it. -/
def opClose := 2
def opOpen := 10
def opItems := 11
def opCertify := 12
def opAccount := 13
def opStep := 14
def opBelow := 15

/-! ## The run

Its first `Leaving.nLen` bytes are those of a note's run, and `stateRead` and `blockRoot` read and write them: its payer, the vault, the account, who is paid, the verifier's program, the digest of the circuit, the
statement, the nullifier or the escrow, the name of what is pinned, the root, the commitment, the root of the map. After them: -/

def rTag := "SSQESRUN"
/-- The settled state's root, the item's id, and for an escrow what it cleared at: the tick, the price, the size and the two rations. -/
def nRoot := aData + 512
def nItem := aData + 544
def nClear := aData + 576
def nLen := 616

/-- What is read next: the state of a note, blocks, nothing; the state of an escrow, its path. -/
def pState := 1
def pBlocks := 2
def pWhole := 3
def pWaits := 4
def pPath := 5

/-- The data of `open_` after the opcode and the salt: the kind, the vault's address, the state's root, the entries that the ledger took in; what is pinned; who is paid, how much, and the nullifier or the escrow. -/
def dKind := 9
def dVault := 10
def dRoot := 42
def dInbox := 74
def dPins := 82
def pinsLen := 136
def dTo := dPins + pinsLen
def dAmount := dTo + 32
def dItem := dAmount + 8
def dMore := dItem + 32
/-- Then the root that a note is spent under, or what the escrow cleared at in 33 bytes; the account's key; and the opening of its record. -/
def moreLen := 33

def kNote := 1
def kLeg := 2

def bName := b0 + 616
def bKind := b0 + 648
def bMore := b0 + 656

/-- The name of what a vault pins, at `bName`: the ledger's instance, the verifier's program, the digests of the two circuits, and the tier. -/
def pins : Stm := .all [putName 0 "SSQESCK1", hash (lit bName) [(lit (nameAt 0), 8), (dat dPins, lit pinsLen)]]

/-- What the proof is bound to: the account's scope, who is paid and how much. -/
def bound (to amount : E) : Stm := framedTo (lit qBind) "solana-squared.frozen-escape/v1" [(lit qScope, 32), (to, 32), (amount, 8)]

/-- The statement of a note, `PanZk.Pool.FrozenEscape.notePublics`, at `pOut`. The asset is lamports, whose name is zero. -/
def noteStatement (root nf : E) (out : E) : Stm := .all [
  Notes.pD 0 root, Notes.pD 4 (lit qScope), Notes.pD 8 nf, Notes.pD 12 (lit bZero), Notes.pW 16 out, Notes.pD 17 (lit qBind), Notes.pRoot 21]

/-- The statement of the money of an escrow, `PanZk.Pool.FrozenEscape.legPublics`. The market is the account's: its pool, lamports, and its token. -/
def legStatement (k clear escrow : E) (out : E) : Stm := .all [
  Notes.pD 0 k kPool, Notes.pD 4 (lit bZero), Notes.pW 8 (w8 k kAsset), Notes.pW 9 0, Notes.pW 10 0, Notes.pW 11 0,
  Notes.pW 12 (w1 clear), .all ((List.range 4).map fun i => Notes.pW (13 + i) (w8 clear (1 + 8 * i))), Notes.pD 17 escrow, Notes.pW 21 0, Notes.pW 22 out, Notes.pD 23 (lit qBind), Notes.pRoot 27]

/-! ## A run begins -/

/-- Accounts: payer (signer), the run, System program. -/
def open_ : Stm :=
  let k := at_ bKey
  let out : E := w8 (dat dAmount)
  let more := dat dMore
  let r := Crossing.rec_
  .all [
    must 1210 (eq (at_ countAt) 3), must 1210 (le (lit (dMore + moreLen + keyLen)) ixl), isSystem 1211 (acct 2), put bRun (acct 1),
    put bKind (w1 (dat dKind)), need 1212 [eq (at_ bKind) (lit kNote), eq (at_ bKind) (lit kLeg)],
    put bKey (dat (dMore + moreLen)), put qO (at_ bKey), zero 32 (lit bZero),
    -- The account of the state.
    copy 32 (lit zState) (dat dRoot) 0, put zInbox (w8 (dat dInbox)), put xAt (dat (dMore + moreLen + keyLen)), put xLeft (ixl - lit (dMore + moreLen + keyLen)),
    .call Crossing.fAccount, must 1213 (eq (at_ xLeft) 0), need 1214 [eq (w8 r 64) 5, eq (w8 r 64) 6],
    .call fVk, same 1215 32 (lit lanes) r 0 32, must 1215 (eq (w8 k kShape) (lit levels)), must 1215 (eq (w8 k (kShape + 8)) (lit Notes.depth)), need 1215 [eq (w1 k kTier) 1, eq (w1 k kTier) 2],
    put bPort 0, .unless (eq (w8 r 160) 0) <| put bPort (w8 r 168),
    must 1216 (ne out 0), must 1216 (lt out limit), must 1216 (le out (at_ bPort)), nonzero 1217 32 (dat dItem),
    pins, need 1218 [eq (w8 (dat dPins) 128) 1, eq (w8 (dat dPins) 128) 2],
    framedTo (lit qScope) "solana-squared.shielded-scope/v1" [(dat dPins, 32), (r, 32)], bound (dat dTo) (dat dAmount),
    .ite (eq (at_ bKind) (lit kNote)) (noteStatement more (dat dItem) out)
      -- A clearing is one that a batch can come to: a price of nothing or a ration of more than a lot is in no state, but it is said here too.
      (.all [must 1219 (lt (w1 more) 128), must 1219 (ne (w8 more 1) 0), must 1219 (ne (w8 more 9) 0), must 1219 (le (w8 more 17) 256), must 1219 (le (w8 more 25) 256),
        legStatement k more (dat dItem) out]),
    putName 0 rTag, create (acct 0) nrun [(lit (nameAt 0), 8), (acct 0 + lit aKey, 32), (ixd + 1, 8)] (lit nLen),
    .st .b8 nrun aData (.lit (word rTag)), copy 32 nrun (acct 0) (nk 0) aKey, copy 32 nrun (dat dVault) (nk 1), copy 32 nrun r (nk 2) 0, copy 32 nrun (dat dTo) (nk 3), copy 32 nrun (dat dPins) (nk 4) 32,
    copy 32 nrun (lit pOut) (nk 6), copy 32 nrun (dat dItem) (nk 7), copy 32 nrun (lit bName) (nk 8), copy 32 nrun r (nk 10) 128,
    .st .b8 nrun (nw 0) (at_ bPort), .st .b8 nrun (nw 1) out, .st .b8 nrun (nw 2) (w8 (dat dPins) 128), copy 32 nrun (dat dRoot) nRoot,
    .ite (eq (at_ bKind) (lit kNote))
      (.all [copy 32 nrun (dat dPins) (nk 5) 64, copy 32 nrun more (nk 9), copy 32 nrun (dat dItem) nItem, .st .b8 nrun (nw 7) (lit pState)])
      (.all [copy 32 nrun (dat dPins) (nk 5) 96, putName 1 "SSQEPNDM", hash (nrun + lit nItem) [(lit (nameAt 1), 8), (dat dItem, 32)], copy 33 nrun more nClear, .st .b8 nrun (nw 7) (lit pWaits)])]

/-! ## The state, the blocks and the path -/

def isRun (a : E) : Stm := .all [put bRun a, owned 1220 nrun, must 1221 (eq (w8 nrun aLen) (lit nLen)), must 1221 (eq (w8 nrun aData) (.lit (word rTag)))]
def ofPayer : Stm := .all [signer 1222 (acct 0), isRun (acct 1), same 1223 32 nrun (acct 0) (nk 0) aKey]

/-- A note's nullifier is in none of the blocks. -/
def noteBlock : Stm := .all [blockRoot, absent 7, blockRead]

/-- The levels of the tree of escrows that wait (`shielded_note::PENDING_DEPTH`). -/
def waitDepth := 24

/-- The escrow and its clearing are a leaf of the escrows that wait. Data: the digest that those are folded over, the leaf's place, and its siblings from the lowest. The state's digest of the notes' tree as it grows, which
`stateRead` left at `nOpen`, is of the first and the root. -/
def path : Stm :=
  let base := at_ gFrom
  .all [
    has 1230 (lit (58 + 50 * waitDepth)), put hI (w8 base 50), must 1231 (eq (.bin .rsh (at_ hI) (lit waitDepth)) 0), put hP (base + 58),
    framedTo (lit qX) "solana-squared.flow-waiting/v1" [(nrun + lit (nk 7), 32), (nrun + lit nClear, 33)] 50,
    put hL 0,
    .loop (.all [
      .ite (eq (.bin .and (.bin .rsh (at_ hI) (at_ hL)) 1) 1) (two50 tNode (at_ hP) (lit qX)) (two50 tNode (lit qX) (at_ hP)), copy 50 (lit qX) (lit lanes),
      put hP (at_ hP + 50), put hL (at_ hL + 1)]) (lt (at_ hL) (lit waitDepth)),
    framed "solana-squared.flow-pending/v2" [(base, 50), (lit qX, 50)], same 1232 50 (lit lanes) nrun 0 nOpen,
    pass (lit (58 + 50 * waitDepth)), .st .b8 nrun (nw 7) (lit pWhole)]

/-- What the run reads next. -/
def next_ : Stm :=
  let ph := nd (nw 7)
  .ite (eq ph (lit pState)) (.all [stateRead, rooted, .st .b8 nrun (nw 7) (lit pBlocks)])
    (.ite (eq ph (lit pWaits)) (.all [stateRead, copy 50 nrun (at_ qI) nOpen 0, .st .b8 nrun (nw 7) (lit pPath)])
      (.ite (eq ph (lit pPath)) path noteBlock))

/-- Data: a 0 and what the run reads next, or a 1 and where that begins in an account and how many bytes. Accounts: the run's payer (signer), the run, and that account. -/
def items : Stm := .all [
  need 1240 [eq (at_ countAt) 2, eq (at_ countAt) 3], ofPayer, put (bNone + aLen) 0, put xFrom (lit bNone), .unless (eq (at_ countAt) 2) <| put xFrom (acct 2), must 1241 (ne (at_ xFrom) nrun),
  put xAt (ixd + 1), put xLeft (ixl - 1), brought, put bAt50 (at_ xBytes), put (bAt50 + 8) (at_ xLen), put gFrom (at_ bAt50), put gEnd (at_ bAt50 + at_ (bAt50 + 8)),
  .unless (eq (at_ gFrom) (at_ gEnd)) <| .loop next_ (ne (at_ gFrom) (at_ gEnd))]

/-! ## The receipt -/

/-- What `escapeFrozen` asks of a receipt: all of its calls have run. -/
def checked := 2
def receiptLen := 448

/-- The run becomes the receipt; `proof` writes which account had the proof and what that is of, where there was one. The first account signed, and has it closed. -/
def become (proof : Stm) : Stm :=
  -- What is kept of the run, while its account is written over.
  let t := lit pBuf
  .all [
    copy 32 t nrun 0 (nk 8), copy 32 t nrun 32 (nk 1), copy 32 t nrun 64 nRoot, copy 32 t nrun 96 nItem, copy 32 t nrun 128 (nk 3), copy 8 t nrun 160 (nw 1),
    -- The word before the last eight of the run's own is what tells the two apart: a run begins with its name, a receipt with 2.
    fillZero (nrun + lit aData) (lit nLen), .st .b8 nrun aData (lit checked), copy 32 nrun t (aData + 8) 0, proof, copy 32 nrun (acct 0) (aData + 104) aKey,
    -- Lean `EscapeStatementV3`: the vault, the root, the item, no mint, who is paid, no decimals, how much.
    copy 32 nrun t (aData + 136) 32, copy 32 nrun t (aData + 168) 64, copy 32 nrun t (aData + 200) 96, copy 32 nrun t (aData + 264) 128, copy 8 nrun t (aData + 304) 160]

/-- The proof of what is private. Accounts: the run's payer, who wrote the account of the proof (signer), the run, the verifier's program, the account of the proof. -/
def certify : Stm :=
  let b := lit bReceipt
  .all [
    must 1250 (eq (at_ countAt) 4), must 1250 (eq ixl 1), ofPayer, must 1251 (eq (nd (nw 7)) (lit pWhole)),
    -- The account of the proof is its writer's, who signs here: the verifier gives its receipt to nobody else.
    ixAccount 0 (acct 0) true true, ixAccount 1 (acct 3) true false, .st .b1 (lit ixData) 0 7, invoke (acct 2 + lit aKey) 2 1 .none,
    zero 88 b, .ask sysReturned [b, 80, lit bBy] bReceiptLen, must 1252 (eq (at_ bReceiptLen) 80), same 1252 32 (lit bBy) nrun 0 (nk 4), must 1252 (eq (w8 b) (.lit (word "PQVERF02"))),
    same 1253 32 b nrun 8 (nk 5), same 1254 32 b nrun 40 (nk 6), must 1255 (eq (w2 b 72) 1), need 1255 [eq (w1 b 74) 1, eq (w1 b 74) 2], must 1255 (le (nd (nw 2)) (w1 b 74)), must 1255 (eq (w1 b 75) 0),
    become (.all [copy 32 nrun (acct 3) (aData + 40) aKey, copy 32 nrun b (aData + 72) 40])]

/-! ## An account that is one item -/

def aTag := "SSQESACT"
/-- How an account is asked for: `Out.kSelf` to `Out.kProved`, or the account of a program that came down. -/
def kGuest := 7
/-- The data after the opcode and the salt: how, the vault's address, the state's root, the entries that the ledger took in, what is pinned, who is paid; whether the account was not made; and the opening of its record, after which comes what
the address is made of where it was not made, and what its kind shows. -/
def dBy := dKind
def dUnmade := dTo + 32
def dOpening := dUnmade + 1

def bItem := b0 + 700
def bLast := b0 + 736

/-- Lamports alone, at an address: a Solana account that has nothing else. -/
def bare : Stm := .all [SealedQueue.isKey 1274 Crossing.rec_ 32 Out.emptyData, must 1274 (eq (w8 Crossing.rec_ 64) 1), allZero 1274 112 Crossing.rec_ 80]
def lamports : Stm := .all [
  put Out.oLam (w8 Crossing.rec_ 72), must 1275 (ne (at_ Out.oLam) 0), must 1275 (lt (at_ Out.oLam) limit), copy 32 (lit Out.oKey) Crossing.rec_, put xAmount (at_ Out.oLam)]

/-- A Solana account without data, whose key signs here: `key` is that account. `made` is 1 where the account of a key was not made. -/
def itself (made key : E) : Stm := .all [
  must 1273 (eq made 0), must 1273 (eq (at_ xLeft) 0), bare, lamports, signer 1276 key, same 1276 32 Crossing.rec_ key 0 aKey]

/-- The account that would have been made of the lamports at an address (`Out.unmade`). -/
def unmade (made : E) : Stm :=
  let u := at_ Out.oUnmade
  .all [
    must 1273 (eq made 1), Crossing.next 1273 Out.oUnmade Out.unmadeLen, bare,
    must 1277 (le (w1 u) 1), .unless (ne (w1 u) 0) <| allZero 1277 32 u 33,
    Out.keyed (w1 u + 5) 1 (w8 Crossing.rec_ 72), copy 32 (lit Out.oKey) Crossing.rec_, copy 32 (lit Out.oVk) u 0 1, copy 32 (lit Out.oCm) u 0 65, put Out.oNonce 0,
    zero 32 (lit Out.oZero), zero 32 (lit Out.oLast), put Out.oLast (w1 u + 5), put (Out.oLast + 8) (w8 u 97),
    compress fPermute (lit Out.oLeg) (lit Out.oZero) (lit Out.oVk), compress fPermute (lit Out.oLeg) (lit Out.oLeg) u 0 0 33, compress fPermute (lit Out.oLeg) (lit Out.oLeg) (lit Out.oCm),
    compress fPermute (lit Out.oLeg) (lit Out.oLeg) (lit Out.oLast), same 1278 32 (lit Out.oLeg) (lit Out.oKey)]

/-- The account of a program that came down: the number that it left L1 under, whose it is, and its bytes, in the data or in an account. One born in the ledger has a digest under another label, and so has
one without data. What went on into a ledger below, or was given to the bridge, is no account of its program. -/
def guest : Stm := .all [
  must 1273 (eq (w1 (dat dUnmade)) 0), must 1279 (eq (w8 Crossing.rec_ 64) 1), allZero 1279 112 Crossing.rec_ 80, need 1279 (Out.emptyData.zipIdx.map fun (w, i) => ne (w8 Crossing.rec_ (32 + 8 * i)) (.lit w)),
  lamports, same 1280 32 Crossing.rec_ (dat dTo), Crossing.next 1279 Out.oFrom 40, put Crossing.xOwner (at_ Out.oFrom + 8),
  putText Crossing.belowAt "SolanaSquared account gone below", putText Crossing.bridgeAt "SolanaSquared bridge program v1.",
  differ 1281 32 (at_ Crossing.xOwner) (lit Crossing.belowAt), differ 1281 32 (at_ Crossing.xOwner) (lit Crossing.bridgeAt),
  put (bNone + aLen) 0, put xFrom (lit bNone), .unless (eq (at_ countAt) 3) <| put xFrom (acct 3), brought,
  Crossing.marked (w8 (at_ Out.oFrom)) (at_ Crossing.xOwner) (at_ xBytes) (at_ xLen), same 1282 32 (lit lanes) Crossing.rec_ 0 32]

/-- The run of an account that leaves with `xAmount`, as far as it is known, under the id at `bItem`. -/
def begun : Stm := .all [
    pins, need 1218 [eq (w8 (dat dPins) 128) 1, eq (w8 (dat dPins) 128) 2],
    put bRun (acct 1), putName 0 aTag, create (acct 0) nrun [(lit (nameAt 0), 8), (acct 0 + lit aKey, 32), (ixd + 1, 8)] (lit nLen),
    .st .b8 nrun aData (.lit (word aTag)), copy 32 nrun (acct 0) (nk 0) aKey, copy 32 nrun (dat dVault) (nk 1), copy 32 nrun (lit Out.oKey) (nk 2), copy 32 nrun (dat dTo) (nk 3), copy 32 nrun (lit Out.oVk) (nk 4),
    copy 32 nrun (lit Out.oCm) (nk 5), copy 32 nrun (lit bName) (nk 8), copy 32 nrun (dat dRoot) nRoot, copy 32 nrun (lit bItem) nItem,
    .st .b8 nrun (nw 0) (at_ Out.oLam), .st .b8 nrun (nw 1) (at_ xAmount)]

/-- An account leaves, or begins to leave by steps. Accounts: payer (signer), the run, System program; and the key (signer), the instructions sysvar, the run that read a one-time signature or the account with the bytes, as its kind asks. -/
def account_ : Stm :=
  let by_ := at_ Out.oKind
  let steps : Stm := .st .b8 nrun (nw 5) by_
  .all [
    need 1270 [eq (at_ countAt) 3, eq (at_ countAt) 4], must 1270 (le (lit dOpening) ixl), isSystem 1271 (acct 2), put Out.oKind (w1 (dat dBy)), must 1272 (le by_ (lit kGuest)),
    .unless (eq (at_ countAt) 4) <| must 1270 (.mk .ge by_ (lit Out.kTreasury)), nonzero 1272 32 (dat dTo),
    -- The account of the settled state.
    copy 32 (lit zState) (dat dRoot) 0, put zInbox (w8 (dat dInbox)), put xAt (dat dOpening), put xLeft (ixl - lit dOpening), .call Crossing.fAccount,
    put Out.oSlot (w8 (at_ Crossing.zOpening) 80), put Out.oPaid 0, copy 32 (lit Out.oName) (dat dVault), put xVault (dat dVault - lit aKey), put xKey (dat dTo - lit aKey), put xAmount 0, zero 64 (lit Out.oVk),
    .unless (eq (at_ countAt) 3) <| put Out.oSys (acct 3),
    .ite (eq by_ (lit Out.kSelf)) (itself (w1 (dat dUnmade)) (acct 3)) <| .ite (eq by_ (lit kGuest)) guest <| .all [
      .ite (eq (w1 (dat dUnmade)) 0) (.all [Out.account, put Out.oNonce (w8 Crossing.rec_ 72)]) (unmade (w1 (dat dUnmade))),
      .ite (lt by_ (lit Out.kTreasury)) (.call Out.fTakes) (must 1273 (eq (at_ xLeft) 0))],
    -- What `fTakes` runs has its stacks where the words of a run are: they are written from here on.
    .ite (eq by_ (lit kGuest)) (copy 32 (lit bItem) Crossing.rec_ 0 32) (.all [putName 1 "SSQEACCT", hash (lit bItem) [(lit (nameAt 1), 8), (lit Out.oKey, 32)]]),
    begun,
    .ite (eq by_ (lit Out.kTreasury)) steps <| .ite (eq by_ (lit Out.kProved)) (.all [steps, .st .b8 nrun (nw 2) (at_ Out.oNonce), .st .b8 nrun (nw 4) (at_ Out.oSlot)]) (become .skip)]

/-! ## Out of a ledger below -/

/-- The data of `below` after who is paid: how many ledgers down the account is; then, in itself after a 0 or in the fourth account after a 1, for each ledger the opening of its record, the two digests that its key is of and how many entries it had
taken in; whether the account was not made; the opening of its record; and what `account_` reads after that. -/
def dDeep := dTo + 32
def mostBelow := 3
def bSeen := b0 + 744
def nameAt_ (i : Nat) : E := lit (Out.dNames + 32 * i)
def mostAt (i : Nat) : Nat := Out.dMost + 8 * i

/-- Into the ledger that an account of the open one is. Its key is `ledgerKey` of what is shown (`PanZk.Zkvm.SolanaSquaredClosing`), which nobody signs for and which is no account's that leaves whole. -/
def into (i : Nat) : Stm :=
  let k := at_ Out.oSaid
  let up (b : E) (ob : Nat := 0) : Stm := compress fPermute (lit Out.oLeg) (lit Out.oLeg) b 0 0 ob
  .all <| [
    .call Crossing.fAccount, need 1320 [eq (w8 Crossing.rec_ 64) 5, eq (w8 Crossing.rec_ 64) 6], Crossing.next 1321 Out.oSaid 72,
    zero 32 (lit Out.oLeg), put Out.oLeg 20, up k, up k 32, zero 32 (lit Out.oLast), put Out.oLast 19] ++ List.replicate 10 (up (lit Out.oLast)) ++ [
    same 1322 32 (lit Out.oLeg) Crossing.rec_ 0 32,
    -- Its name, which whoever is in it signs for (`crossing::name_below`), and what is held for it.
    zero 32 (lit Out.oZero), compress fPermute (lit Out.oName) (lit Out.oZero) (lit Out.oName), compress fPermute (lit Out.oName) (lit Out.oName) Crossing.rec_, copy 32 (nameAt_ i) (lit Out.oName),
    put (mostAt i) 0, .unless (eq (w8 Crossing.rec_ 160) 0) <| put (mostAt i) (w8 Crossing.rec_ 168), must 1323 (lt (at_ (mostAt i)) limit),
    copy 32 (lit zState) Crossing.rec_ 0 128, put zInbox (w8 k 64)]

/-- `xAmount` more is written out of the holding account number `i` on the way, whose record of that is `c`. -/
def counted (i : Nat) (c : E) : Stm :=
  let seeds : List (E × E) := [(lit (nameAt 0), 8), (dat dVault, 32), (dat dRoot, 32), (nameAt_ i, 32)]
  let left : E := w8 c (aData + 8)
  .all [
    putName 0 "SSQECNT0",
    Crossing.ifOwned c (.all [findPda seeds, isPda 1330 c, must 1330 (eq (w8 c aLen) 16), must 1330 (eq (w8 c aData) (.lit (word "SSQECNT0")))]) (.all [create (acct 0) c seeds 16, .st .b8 c aData (.lit (word "SSQECNT0"))]),
    must 1331 (le left (at_ (mostAt i))), must 1331 (le (at_ xAmount) (at_ (mostAt i) - left)), .st .b8 c (aData + 8) (left + at_ xAmount)]

/-- The share's own record says who is paid and how much: a receipt for it can be had again, and it is counted once. -/
def shared_ (p : E) : Stm :=
  let seeds : List (E × E) := [(lit (nameAt 0), 8), (dat dVault, 32), (dat dRoot, 32), (lit bItem, 32)]
  .all [
    putName 0 "SSQETAKN", put bSeen 0,
    Crossing.ifOwned p
      (.all [findPda seeds, isPda 1332 p, must 1332 (eq (w8 p aLen) 48), must 1332 (eq (w8 p aData) (.lit (word "SSQETAKN"))), same 1333 32 p (dat dTo) (aData + 8), must 1333 (eq (w8 p (aData + 40)) (at_ xAmount)), put bSeen 1])
      (.all [create (acct 0) p seeds 48, .st .b8 p aData (.lit (word "SSQETAKN")), copy 32 p (dat dTo) (aData + 8), .st .b8 p (aData + 40) (at_ xAmount)])]

/-- An account of a ledger below, whole. Accounts: payer (signer), the receipt, System program, the account that has what is not in the instruction, the key (signer), the instructions sysvar or the run that read a one-time signature, the
share's record, and the count of each ledger on the way, the vault's first. -/
def below : Stm :=
  let by_ := at_ Out.oKind
  let deep : E := w1 (dat dDeep)
  let to (i : Nat) (s : Stm) : Stm := .unless (le deep (lit i)) s
  .all <| [
    must 1270 (le (lit (dDeep + 2)) ixl), must 1340 (ne deep 0), must 1340 (le deep (lit mostBelow)), must 1270 (eq (at_ countAt) (deep + 6)), isSystem 1271 (acct 2), put Out.oKind (w1 (dat dBy)), must 1272 (le by_ (lit Out.kRuns)), nonzero 1272 32 (dat dTo),
    put xFrom (acct 3), put xAt (dat (dDeep + 1)), put xLeft (ixl - lit (dDeep + 1)), brought, put xAt (at_ xBytes), put xLeft (at_ xLen),
    copy 32 (lit zState) (dat dRoot) 0, put zInbox (w8 (dat dInbox)), copy 32 (lit Out.oName) (dat dVault)] ++ (List.range mostBelow).map (fun i => to i (into i)) ++ [
    Crossing.next 1273 Out.dI 1, put Out.dI (w1 (at_ Out.dI)), must 1273 (le (at_ Out.dI) 1), .call Crossing.fAccount,
    -- What its holder signs names the ledger that it is in.
    put Out.oPaid 0, put xVault (lit Out.oName - lit aKey), put xKey (dat dTo - lit aKey), put xAmount 0, zero 64 (lit Out.oVk), put Out.oSys (acct 4),
    .ite (eq by_ (lit Out.kSelf)) (itself (at_ Out.dI) (acct 4)) <| .all [.ite (eq (at_ Out.dI) 0) Out.account (unmade (at_ Out.dI)), .call Out.fTakes],
    putName 1 "SSQEBELO", hash (lit bItem) [(lit (nameAt 1), 8), (lit Out.oName, 32), (lit Out.oKey, 32)], shared_ (acct 5)] ++
    (List.range mostBelow).map (fun i => .unless (eq (at_ bSeen) 1) <| to i (counted i (acct (6 + i)))) ++ [
    begun, become .skip]

/-- One update of a treasury's circuit, on from the count that the steps before left. Its owner signs in the transaction for the counts and for whether it is the last. Account: the instructions sysvar. -/
def update : Stm := .all [
  must 1290 (eq (at_ countAt) 3), put Out.oSys (acct 2), Crossing.next 1290 Out.oIdx 1, put Out.oIdx (w1 (at_ Out.oIdx)), Out.treasuryS, put (Out.oLast + 24) (at_ bLast), Out.word_, .call Out.fSigned]

/-- One leg of an account under a book's key (`Out.leaveS`), by what the program of a last proof says that it checked (`Settle.take`): the key is of that program, of its circuit, and of the words of the statement that no proof may choose. Data: the
commitment after it, the lamports it releases, and the slot it is for. Accounts: that program's, and the vault, which has the slot of the last settlement. -/
def leg : Stm :=
  let c := acct 2
  let v := acct 3
  let d := at_ Out.oSaid
  let since : E := w8 v (aData + Clean.v3LastSettleSlot)
  let w (i : Nat) : Nat := aData + 136 + 8 * i
  let up (b : E) (ob : Nat := 0) : Stm := compress fPermute (lit Out.oLeg) (lit Out.oLeg) b 0 0 ob
  let ups (b : E) (ob : Nat := 0) : Stm := compress fPermute (lit Out.oTx) (lit Out.oTx) b 0 0 ob
  .all [
    must 1290 (eq (at_ countAt) 4), must 1300 (.mk .ge (w8 c aLen) (lit receiptLen)), must 1300 (eq (w8 c aData) (lit checked)), allZero 1300 56 c (w Settle.statementLen), must 1301 (eq (at_ xLeft) 48), Crossing.next 1301 Out.oSaid 48,
    -- No other vault pays by this run, so what is at its address is what it says of itself.
    same 1302 32 v nrun aKey (nk 1), must 1302 (.mk .ge (w8 v aLen) (lit Clean.vaultV3Len)), same 1302 32 v nrun (aData + Clean.v3StateRoot) nRoot,
    clock, must 1303 (le since (w8 d 40)), must 1303 (le (w8 d 40) slotNow), must 1303 (le (slotNow - w8 d 40) (lit Out.proofAge)),
    put xAmount (w8 d 32), must 1304 (le (at_ Out.oPaid) (at_ Out.oLam)), must 1304 (le (at_ xAmount) (at_ Out.oLam - at_ Out.oPaid)),
    put Out.oSlot (nd (nw 4)), must 1305 (le (at_ Out.oSlot) (.lit 0xffffffffffffffff - (w8 d 40 - since))), put Out.oSlot (at_ Out.oSlot + (w8 d 40 - since)), put Out.oNonce (nd (nw 2) + nd (nw 3)),
    -- The transaction: who is paid, and whether it is the last; and then the leg.
    zero 32 (lit Out.oTx), zero 32 (lit Out.oLeg), zero 32 (lit Out.oLast), put Out.oLast 12, put (Out.oLast + 8) (at_ bLast), ups (lit Out.oName), ups (lit Out.oKey), ups nrun (nk 3), ups (lit Out.oLast),
    up (lit Out.oTx), up (lit Out.oKey), up d, put (Out.oLast + 8) 0, put Out.oLast (0 - at_ xAmount), up (lit Out.oLast), up (lit Out.oCm), up (lit Out.oVk), up (lit Out.oName),
    put Out.oLast 1, put (Out.oLast + 8) (at_ Out.oNonce), put (Out.oLast + 16) (at_ Out.oSlot), up (lit Out.oLast), same 1306 32 c (lit Out.oLeg) (w Settle.bPre),
    -- The key.
    copy 32 (lit bZero) c 0 (w 0), copy 8 (lit bZero) c 32 (w 10), putName 1 "SSQLAST1", hash (lit bItem) [(lit (nameAt 1), 8), (c + lit aOwner, 32), (c + lit (aData + 8), 32), (lit bZero, 40)],
    framed "solana-squared.vk.book/v1" [(lit bItem, 32)], same 1307 32 (lit lanes) (lit Out.oVk),
    .st .b8 nrun (nw 3) (nd (nw 3) + 1), copy 32 nrun d (nk 5)]

/-- One step of an account that leaves by steps. Data: whether it is the last, and what its kind shows. Accounts: the run's payer (signer), the run, and those of its kind. The last makes the run a receipt for all that the steps released. -/
def step : Stm := .all [
  need 1290 [eq (at_ countAt) 3, eq (at_ countAt) 4], must 1290 (le 2 ixl), signer 1291 (acct 0), put bRun (acct 1), owned 1292 nrun, must 1292 (eq (w8 nrun aLen) (lit nLen)), must 1292 (eq (w8 nrun aData) (.lit (word aTag))),
  same 1293 32 nrun (acct 0) (nk 0) aKey, put bLast (w1 ixd 1), must 1294 (le (at_ bLast) 1), put xAt (ixd + 2), put xLeft (ixl - 2),
  copy 32 (lit Out.oName) nrun 0 (nk 1), copy 32 (lit Out.oKey) nrun 0 (nk 2), copy 32 (lit Out.oVk) nrun 0 (nk 4), copy 32 (lit Out.oCm) nrun 0 (nk 5), put xKey (nrun + lit (nk 3) - lit aKey),
  put Out.oLam (nd (nw 0)), put Out.oPaid (nd (nw 1)), put Out.oKind (nd (nw 5)),
  .ite (eq (at_ Out.oKind) (lit Out.kTreasury)) update leg,
  .st .b8 nrun (nw 1) (at_ Out.oPaid + at_ xAmount),
  .unless (eq (at_ bLast) 0) <| .all [must 1295 (ne (nd (nw 1)) 0), become .skip]]

/-- A run that reads the signature of the last one-time key (`Consent`), for a vault that is not asked. Data: a salt, the account's address, its key, who is paid, the signature's salt, the generation of the key, and the vault's address. Accounts: payer (signer), the run,
System program. -/
def consent : Stm :=
  let r := acct 1
  .all [
    must 1310 (eq (at_ countAt) 3), must 1310 (eq ixl 153), isSystem 1311 (acct 2), zero 32 (lit Consent.cZero), copy 32 (lit Consent.cMessage) (lit Consent.cZero),
    compress fPermute (lit Consent.cMessage) (lit Consent.cMessage) ixd 0 0 121, compress fPermute (lit Consent.cMessage) (lit Consent.cMessage) ixd 0 0 9, compress fPermute (lit Consent.cMessage) (lit Consent.cMessage) ixd 0 0 73,
    zero 32 (lit Consent.cBlock), put Consent.cBlock 10, compress fPermute (lit Consent.cMessage) (lit Consent.cMessage) (lit Consent.cBlock),
    putName 0 "SSQRUN01", create (acct 0) r [(lit (nameAt 0), 8), (ixd + 121, 32), (acct 0 + lit aKey, 32), (ixd + 1, 8)] (lit Consent.runLen),
    .st .b8 r aData (.lit (word "SSQRUN01")), copy 32 r (acct 0) (aData + Consent.rPayer) aKey, copy 32 r ixd (aData + Consent.rVault) 121, copy 32 r (lit Consent.cMessage) (aData + Consent.rMessage) 0,
    put Consent.cBlock (w8 ixd 105), compress fPermute (r + lit (aData + Consent.rDigits)) (lit Consent.cMessage) (lit Consent.cBlock), copy 32 r ixd (aData + Consent.rKey) 41,
    .st .b8 r (aData + Consent.rOp) (lit Consent.kConsent), .st .b8 r (aData + Consent.rLeft) (lit (Consent.chains + 1)),
    .st .b8 r (aData + Consent.rWhich) (.bin .or (.bin .lsh (w8 ixd 113) (lit Consent.keyDepth)) (lit Consent.lastKey)), .st .b8 r (aData + Consent.rSoFar + 8) (.bin .rsh (w8 r (aData + Consent.rWhich)) (lit Consent.keyDepth))]

/-- Accounts: who opened it (signer), a run or a receipt, and who has its lamports. -/
def shut : Stm := .all [
  must 1260 (eq (at_ countAt) 3), must 1260 (eq ixl 1), signer 1261 (acct 0), put bRun (acct 1), owned 1262 nrun, must 1262 (eq (w8 nrun aLen) (lit nLen)),
  .ite (eq (w8 nrun aData) (lit checked)) (same 1263 32 nrun (acct 0) (aData + 104) aKey) (.all [need 1263 [eq (w8 nrun aData) (.lit (word rTag)), eq (w8 nrun aData) (.lit (word aTag))], same 1263 32 nrun (acct 0) (nk 0) aKey]),
  close nrun (acct 2)]

/-! ## The program -/

def handlers : List (Nat × Stm) := [(opClose, shut), (opOpen, open_), (opItems, items), (opCertify, certify), (opAccount, account_), (opStep, step), (opBelow, below),
  (Consent.opOpen, consent), (Consent.opItems, Consent.items), (Consent.opClose, Consent.shut)]

/-- Those that are not the vault's: the entry and these. They call functions of the vault's by the numbers these have there. -/
def dispatch : Stm := .all <| [accounts, must 7 (ne ixl 0), put tagAt (w1 ixd)] ++
  (handlers.zipIdx.map fun ((op, _), i) => .unless (ne (at_ tagAt) (lit op)) (.call (fHandlers + i))) ++
  [need 8 (handlers.map fun (op, _) => eq (at_ tagAt) (lit op))]

/-- The calls that a statement makes. -/
def calls : Stm → List Nat
  | .call n => [n]
  | .seq a b | .ite _ a b => calls a ++ calls b
  | .unless _ s | .loop s _ => calls s
  | _ => []

/-- The vault's functions, but for those of `Out`, which have the numbers here that they have in the program they were written for. In this vault's table others are there, of an account of claims, and nothing of a note's calls them (`image`). -/
def shared : List Stm := statements.take Out.fSigned ++ Out.parts ++ (statements.take fHandlers).drop (Out.fTakes + 1)
/-- What they call, directly or through others. -/
def called : Nat → List Nat → List Nat
  | 0, l => l
  | n + 1, l => called n (l ++ l.flatMap fun i => calls (shared.getD i .skip)).eraseDups
def kept : List Nat := called 8 (handlers.flatMap fun (_, s) => calls s)

/-- The functions of the vault that these need are where the vault has them, and there is nothing in the place of the others. -/
def functions : List Stm := dispatch :: ((shared.zipIdx.drop 1).map fun (s, i) => if kept.contains i then s else .skip) ++ handlers.map (·.2)

def image : Except String Assembled :=
  if !(handlers.map (·.1)).Nodup then .error "two instructions with one opcode" else
  if shared.length != fHandlers then .error "the handlers are not where the entry calls them" else
  if (called 8 ([shut, open_, items, certify].flatMap calls)).any (fun i => Out.fSigned ≤ i && i ≤ Out.fTakes) then .error "a note's run calls a function that is another's here" else
  if !(functions.all fun s => (calls s).all fun i => i < functions.length && (i ≥ fHandlers || kept.contains i)) then .error "a call of a function that is not there" else
  buildOf functions

theorem loaded {out : Assembled} (h : image = .ok out) : Loaded out.prog functions := by
  unfold image at h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  split at h; · cases h
  exact buildOf_loaded h

/-- **What the program in the file accepts**: whatever it is given, when it ends with success the entry has a meaning, which is the memory it ends with. -/
theorem accepted_means {out : Assembled} (b : image = .ok out) {h : SyscallHandler} {S : Runtime} (hS : Answers h S) {vm v : VmState} (V : Entry vm) {k : Nat}
    (e : Accepts out.prog h k vm v) : dispatch.eval S functions k 0 vm.mem = .ok v.mem :=
  accepted (loaded b) hS rfl V e

#assert_std_axioms loaded accepted_means

end SolanaLift.Shown.EscapeItem
