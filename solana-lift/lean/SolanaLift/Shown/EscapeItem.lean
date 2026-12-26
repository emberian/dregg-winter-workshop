-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.NoteOut
import SolanaLift.Vault.Emitted

/-!
# What leaves a frozen vault beside its verifier

`SolanaLift.Vault.Clean.escapeFrozen` pays an item of a frozen ledger once, on a receipt whose program and circuit the vault pinned when it was made (`escape_vk_hash`). This is that program. It says of a state
root that an account of private notes has the item, and never sees a vault: the vault compares the root and its own address with the receipt's words.

An item is of one of two kinds (`PanZk.Zkvm.ShieldedFlowFrozenExit`):

* **A note** that no settled leg spent, under its nullifier (`PanZk.Pool.FrozenEscape.noteCircuit`). Its root is one that the state keeps, and its nullifier is in none of the blocks of the ladder.
* **The money of an escrow that waits**: a batch cleared an order of the flow curve and its owner has not settled it. The escrow and what it cleared at are a leaf of the tree of those that wait
  (`shielded_note::pending_growing`), and its owner's key opens the leg (`PanZk.Pool.FrozenEscape.legCircuit`). Its id is Keccak-256 of `SSQEPNDM` and the escrow. The other leg is the account's own token, which no vault
  holds: there is no receipt for it.

The proof of what is private is a slab proof that the verifier's program checks, as it does every spend. What is public is opened here: the state root to the account's record, its key, the notes' state, and then
the blocks or the path. That is more hashing than one transaction has units for, so it is a run, an account of its own, which `certify` makes into the receipt.

**What a vault pins** is the program and one name (`pins`): the ledger's instance, by which nullifiers are scoped, the verifier's program, the digests that it seals the two circuits under, and the least tier. Whoever opens a run
shows them, and a receipt that has other ones has another name.
-/

namespace SolanaLift.Shown.EscapeItem
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Shown.Notes SolanaLift.Shown.Notes.Leaving
open SolanaLift.Vault.Crossing (xAt xLeft xFrom xBytes xLen brought zState zInbox)

set_option autoImplicit false

/-- The opcodes. To close is 2, with the accounts that a last proof's program takes for it. -/
def opClose := 2
def opOpen := 10
def opItems := 11
def opCertify := 12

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

/-- The run becomes the receipt. Accounts: the run's payer, who wrote the account of the proof (signer), the run, the verifier's program, the account of the proof. -/
def certify : Stm :=
  let b := lit bReceipt
  -- What is kept of the run, while its account is written over.
  let t := lit pBuf
  .all [
    must 1250 (eq (at_ countAt) 4), must 1250 (eq ixl 1), ofPayer, must 1251 (eq (nd (nw 7)) (lit pWhole)),
    -- The account of the proof is its writer's, who signs here: the verifier gives its receipt to nobody else.
    ixAccount 0 (acct 0) true true, ixAccount 1 (acct 3) true false, .st .b1 (lit ixData) 0 7, invoke (acct 2 + lit aKey) 2 1 .none,
    zero 88 b, .ask sysReturned [b, 80, lit bBy] bReceiptLen, must 1252 (eq (at_ bReceiptLen) 80), same 1252 32 (lit bBy) nrun 0 (nk 4), must 1252 (eq (w8 b) (.lit (word "PQVERF02"))),
    same 1253 32 b nrun 8 (nk 5), same 1254 32 b nrun 40 (nk 6), must 1255 (eq (w2 b 72) 1), need 1255 [eq (w1 b 74) 1, eq (w1 b 74) 2], must 1255 (le (nd (nw 2)) (w1 b 74)), must 1255 (eq (w1 b 75) 0),
    copy 32 t nrun 0 (nk 8), copy 32 t nrun 32 (nk 1), copy 32 t nrun 64 nRoot, copy 32 t nrun 96 nItem, copy 32 t nrun 128 (nk 3), copy 8 t nrun 160 (nw 1),
    -- The word before the last eight of the run's own is what tells the two apart: a run begins with its name, a receipt with 2.
    fillZero (nrun + lit aData) (lit nLen), .st .b8 nrun aData (lit checked), copy 32 nrun t (aData + 8) 0, copy 32 nrun (acct 3) (aData + 40) aKey, copy 32 nrun b (aData + 72) 40, copy 32 nrun (acct 0) (aData + 104) aKey,
    -- Lean `EscapeStatementV3`: the vault, the root, the item, no mint, who is paid, no decimals, how much.
    copy 32 nrun t (aData + 136) 32, copy 32 nrun t (aData + 168) 64, copy 32 nrun t (aData + 200) 96, copy 32 nrun t (aData + 264) 128, copy 8 nrun t (aData + 304) 160]

/-- Accounts: who opened it (signer), a run or a receipt, and who has its lamports. -/
def shut : Stm := .all [
  must 1260 (eq (at_ countAt) 3), must 1260 (eq ixl 1), signer 1261 (acct 0), put bRun (acct 1), owned 1262 nrun, must 1262 (eq (w8 nrun aLen) (lit nLen)),
  .ite (eq (w8 nrun aData) (lit checked)) (same 1263 32 nrun (acct 0) (aData + 104) aKey) (.all [must 1263 (eq (w8 nrun aData) (.lit (word rTag))), same 1263 32 nrun (acct 0) (nk 0) aKey]),
  close nrun (acct 2)]

/-! ## The program -/

def handlers : List (Nat × Stm) := [(opClose, shut), (opOpen, open_), (opItems, items), (opCertify, certify)]

/-- Those that are not the vault's: the entry and the four. The four call functions of the vault's by the numbers these have there. -/
def dispatch : Stm := .all <| [accounts, must 7 (ne ixl 0), put tagAt (w1 ixd)] ++
  (handlers.zipIdx.map fun ((op, _), i) => .unless (ne (at_ tagAt) (lit op)) (.call (fHandlers + i))) ++
  [need 8 (handlers.map fun (op, _) => eq (at_ tagAt) (lit op))]

/-- The calls that a statement makes. -/
def calls : Stm → List Nat
  | .call n => [n]
  | .seq a b | .ite _ a b => calls a ++ calls b
  | .unless _ s | .loop s _ => calls s
  | _ => []

def shared : List Stm := statements.take fHandlers
/-- What the four call, directly or through others. -/
def called : Nat → List Nat → List Nat
  | 0, l => l
  | n + 1, l => called n (l ++ l.flatMap fun i => calls (shared.getD i .skip)).eraseDups
def kept : List Nat := called 8 (handlers.flatMap fun (_, s) => calls s)

/-- The functions of the vault that these need are where the vault has them, and there is nothing in the place of the others. -/
def functions : List Stm := dispatch :: ((shared.zipIdx.drop 1).map fun (s, i) => if kept.contains i then s else .skip) ++ handlers.map (·.2)

def image : Except String Assembled :=
  if !(handlers.map (·.1)).Nodup then .error "two instructions with one opcode" else
  if shared.length != fHandlers then .error "the handlers are not where the entry calls them" else
  if !(functions.all fun s => (calls s).all fun i => i < functions.length && (i ≥ fHandlers || kept.contains i)) then .error "a call of a function that is not there" else
  buildOf functions

theorem loaded {out : Assembled} (h : image = .ok out) : Loaded out.prog functions := by
  unfold image at h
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
