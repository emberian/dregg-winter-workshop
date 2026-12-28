-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.EscapeItemBase
import SolanaLift.Shown.EscapeBasis

/-!
# A bearer right leaves by its share of an issuer

Instruction 16 reads the same two streams as StepExit. Three transactions spread
the account paths over three compute budgets. The issuer and its debt are opened
first. Then the registry and the committed books give the price. Last come the
holder and its cell. A public holder signs that transaction. For a pool the run
continues with the unspent blocks and the proof of one note. Only then are the
three counts advanced, once per id (FrozenVenueRights.bounded and all_fit).
-/
namespace SolanaLift.Shown.EscapeItem.Rights
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Shown.Notes SolanaLift.Shown.Notes.Leaving
open SolanaLift.Vault.Crossing (xAt xLeft xFrom xBytes xLen xAmount brought zState zInbox rec_)
set_option autoImplicit false

def op := 16
def pricing := 6
def redeeming := 7

/-- While quoting, keys 2,4,5,6,7 are home, right, state, registry, issuer key.
Words 0..6 are units, requested payment, nonce, port, debt, kind, inbox. -/
def keyAt (i : Nat) := nrun + lit (nk i)
def home := keyAt 2
def vk := keyAt 4
def units := nd (nw 0)
def port := nd (nw 3)
def debt := nd (nw 4)
def kind := nd (nw 5)
def setW (i : Nat) (v : E) : Stm := .st .b8 nrun (nw i) v
def base := own + 16000
def tmp := base + 128
def owner := base + 192
def accountVk := base + 224
def commitment := base + 256
def balance := base + 288
def due := base + 296
def a := base + 304
def b := base + 312
def c := base + 320
def d := base + 328
def z := base + 336
def e := base + 344
def f := base + 352
def i := base + 360
def j := base + 368
def v := base + 376
def t := base + 384
def sum := base + 392
def reserve := base + 400
def loadedAt := base + 408

/-- The usual Shown.gBlock overlaps the live Crossing cursor. -/
def linkWords (x y m n : E) : Stm := .all [
  put base x, put (base + 8) y, put (base + 16) m, put (base + 24) n, link_ (lit base)]

def take (o n : Nat) : Stm := Crossing.next 1600 o n
def blob (o len : Nat) : Stm := .all [
  take len 4, put len (w4 (at_ len)), must 1600 (le (at_ len) (at_ xLeft)),
  put o (at_ xAt), put xAt (at_ xAt + at_ len), put xLeft (at_ xLeft - at_ len)]
def stream (start : Nat) (src : E) : Stm := .all [
  must 1600 (lt (lit start) ixl), put xFrom src, must 1600 (ne src nrun),
  put xAt (dat start), put xLeft (ixl - lit start), brought, put xAt (at_ xBytes), put xLeft (at_ xLen)]
def endStream : Stm := must 1600 (eq (at_ xLeft) 0)
def stateRoot : Stm := .all [copy 32 (lit zState) nrun 0 nRoot, put zInbox (nd (nw 6))]
def plus (o : Nat) (n : E) : Stm := .all [
  must 1601 (le n (.lit 0xffffffffffffffff - at_ o)), put o (at_ o + n)]

/-- The first word is the Step asset number. The other three are indispensable:
the full key is registered, and is used on both sides. -/
def rightKey : Stm := .all [
  zero 56 (lit base), copy 32 (lit base) home, put (base + 56) kind,
  framedTo vk "solana-squared.owing-port/v1" [(lit base, 50), (lit (base + 56), 8)],
  putText tmp "DRGRIGHT/v1", clearFrom 0, copy 11 (lit lanes) (lit tmp),
  copy 50 (lit lanes) (lit base) 11, copy 8 (lit lanes) (lit base) 61 56,
  .st .b1 (lit lanes) 69 31, put (lanes + 128) (.lit 0x8000000000000000), .call fPermute,
  .st .b8 vk 0 (.bin .or (at_ lanes) (.lit 0x8000000000000000))]

/-- The plain cell is at home_of(vk, None, [0, tail], first). -/
def cell (who : E) : Stm := .all [
  .call Crossing.fAccount, must 1602 (eq (w8 rec_ 64) 5), allZero 1602 32 rec_ 96,
  same 1602 32 rec_ vk 32, same 1602 24 rec_ who 136 8,
  zero 32 (lit tmp), chain0, link_ vk, link_ (lit tmp), copy 24 (lit tmp) who 8 8,
  link_ (lit tmp), linkWords 5 (w8 who) 0 0, same 1602 32 rec_ (lit gChain)]

/-- Payer, run, System, data. The regular account header names what the owner
expects to be paid. The stream is the prefix of Quote::read through the debt. -/
def issue : Stm := .all [
  must 1603 (eq (at_ countAt) 4), isSystem 1603 (acct 2), must 1603 (lt (lit dItem) ixl),
  nonzero 1603 32 (dat dTo), put bRun (acct 1), stream dItem (acct 3),
  zero 96 (lit Out.oKey), zero 32 (lit bItem), put Out.oLam 0, put xAmount (w8 (dat dAmount)),
  begun, .st .b8 nrun aData (.lit (word rTag)), setW 7 (lit pricing), setW 6 (w8 (dat dInbox)),
  take a 16, setW 5 (w8 (at_ a)), setW 0 (w8 (at_ a) 8), must 1604 (ne units 0),
  stateRoot, .call Crossing.fAccount, must 1605 (eq (w8 rec_ 64) 5),
  copy 32 home rec_, copy 32 (keyAt 5) rec_ 0 128, copy 32 (keyAt 6) (at_ Crossing.zOpening) 0 32,
  copy 32 (keyAt 7) rec_ 0 32, setW 2 (w8 rec_ 72),
  must 1606 (ne (w8 rec_ 160) 0), setW 3 (w8 rec_ 168), must 1606 (ne port 0), must 1606 (lt port limit),
  rightKey, cell home, endStream, setW 4 (0 - w8 rec_ 128),
  must 1607 (le units debt), must 1607 (lt debt limit)]

def registered : Stm := .all [
  zero 32 (lit tmp), comp (lit Crossing.zHome) (lit tmp) vk,
  comp (lit Crossing.xNode) (lit Crossing.zHome) (lit tmp), Crossing.rise,
  same 1608 32 (lit Crossing.xNode) (keyAt 6)]

def checkKey (label : String) (ps : List (E × E)) : Stm :=
  framed label ps ++ same 1609 32 (lit lanes) (keyAt 7)
def checkState (label : String) (ps : List (E × E)) : Stm :=
  framed label ps ++ same 1610 32 (lit lanes) (keyAt 5)

/-- The posted cover is still in the state after its first and only sale. -/
def cover : Stm := .all [
  must 1611 (eq kind 0), must 1611 (eq debt 1), must 1611 (eq (nd (nw 2)) 1), take a 40,
  checkKey "solana-squared.vk.bearer-cover/v1" [],
  zero 56 (lit base), copy 32 (lit base) (at_ a), put due (w8 (at_ a) 32),
  framedTo (lit tmp) "solana-squared.polytope-escrow/v1" [(lit base, 50), (lit due, 8)],
  chain0, link_ (keyAt 7), linkWords 0 0 0 0, link_ (lit tmp), linkWords 5 0 0 0, same 1612 32 home (lit gChain),
  chain0, link_ (lit tmp), linkWords 1 0 0 0, same 1612 32 (keyAt 5) (lit gChain)]

/-- All sales are backed. Only the sold lots of this bin are native. -/
def ladder : Stm :=
  let raw := at_ b
  let lots := w4 raw 12
  let cursor := w4 raw 16
  let lot := at_ d
  .all [
    must 1613 (eq debt 1), take a 24, blob b c,
    framedTo (lit tmp) "solana-squared.vk.dark-ladder/v1" [(at_ a, 24)] 50,
    checkKey "solana-squared.vk.bearer-ladder/v1" [(lit tmp, 50)],
    checkState "solana-squared.dark-ladder.state/v2" [(raw, at_ c)],
    must 1613 (le 36 (at_ c)), must 1613 (eq (w4 raw) 0x32564c44),
    must 1613 (eq (at_ c) (36 + lots * 48)), must 1613 (le cursor lots),
    must 1614 (le (lots - cursor) (w8 raw 20)), must 1614 (le (w8 raw 28) port),
    put i 0, put d (raw + 36), put due 0, put sum 0,
    .unless (eq lots 0) <| .loop (.all [
      Kit.when (lt (at_ i) cursor) (plus sum (w8 lot 40)),
      Kit.when (eq (w8 lot 32) (.bin .rsh kind 1)) <| .all [
        must 1615 (eq (w8 lot) kind), allZero 1615 24 lot 8, Kit.when (lt (at_ i) cursor) (plus due (w8 lot 40))],
      put i (at_ i + 1), put d (lot + 48)]) (lt (at_ i) lots),
    must 1614 (le (at_ sum) (w8 raw 28))]

/-- The high and low words of a Q62 index difference, including a borrow.
The integer part must fit before multiplication. -/
def earned (current start : E) : Stm :=
  let low := base + 416
  let high := base + 424
  let integer := base + 432
  .all [
    must 1616 (le (w8 start 8) (w8 current 8)),
    put high (w8 current 8 - w8 start 8), put low (w8 current - w8 start),
    Kit.when (lt (w8 current) (w8 start)) (.all [must 1616 (ne (at_ high) 0), put high (at_ high - 1)]),
    must 1616 (lt (at_ high) limit),
    put integer (.bin .or (.bin .lsh (at_ high) 2) (.bin .rsh (at_ low) 62)),
    must 1616 (le (at_ integer) (.bin .div (.lit 0xffffffffffffffff) units)),
    plus due (at_ integer * units),
    EscapeBasis.part units (.bin .and (at_ low) (limit - 1)) limit t, plus due (at_ t)]

/-- The lot book, dealer cash and the two accrual indices of the actual cohort.
The gauge has its own balance. -/
def venue : Stm :=
  let key := at_ a
  let books := at_ c
  let cash := w8 books 24
  let lots := w8 books 16
  let lot := w8 key 8
  let cur := at_ f
  let stop := books + at_ d
  let dealerCash := base + 440
  let cohort := base + 448
  let depth_ := base + 456
  let addPart (n : E) := EscapeBasis.part units n (at_ depth_) t ++ plus due (at_ t)
  .all [
    blob a b, blob c d, take e 50,
    checkKey "solana-squared.vk.autopoietic-venue/v1" [(key, at_ b)],
    checkState "solana-squared.autopoietic-venue.state/v1" [(books, at_ d), (at_ e, 50)],
    must 1617 (le 32 (at_ b)), must 1617 (le 33 (at_ d)), must 1617 (le (w1 books 32) 1),
    put dealerCash 0, put f (books + 33),
    Kit.when (eq (w1 books 32) 1) <| .all [
      must 1617 (le (cur + 20) stop), put dealerCash (w8 cur 8), put f (cur + 20 + w4 cur 16 * 8)],
    must 1617 (le (cur + 4) stop), put i (w4 cur), put f (cur + 4),
    must 1617 (le (cur + at_ i * 48 + 48) stop),
    put depth_ 0, put cohort 0, must 1618 (ne (at_ i) 0),
    .loop (.all [
      plus depth_ (w8 cur 40),
      Kit.when (eq (w8 cur + limit) kind) (.all [
        must 1618 (eq (at_ cohort) 0), must 1618 (eq (w8 cur 40) debt), put cohort (cur + 8)]),
      put f (cur + 48), put i (at_ i - 1)]) (ne (at_ i) 0),
    must 1618 (ne (at_ cohort) 0), put due 0, put reserve 0,
    Kit.when (eq (w8 key) 0) <| .all [
      Kit.when (ne lot 0) (must 1619 (le lots (.bin .div (.lit 0xffffffffffffffff) lot))),
      EscapeBasis.part units lots (at_ depth_) t, put due (at_ t * lot), put reserve (lots * lot)],
    Kit.when (eq (w8 key 16) 0) <| .all [
      put due 0, addPart cash, addPart (at_ dealerCash), earned cur (at_ cohort),
      put reserve cash, plus reserve (at_ dealerCash), plus reserve (w8 cur 32)],
    Kit.when (eq (w8 key 24) 0) <| .all [
      earned (cur + 16) (at_ cohort + 16), plus reserve (w8 cur 40)],
    must 1619 (le (at_ reserve) port), must 1619 (le (at_ due) (at_ reserve))]

/-- Recover the number of sets before normalization. Count all legs, including
those held by someone other than this claimant, at the opened market's prices. -/
def dealer : Stm :=
  let raw := at_ b
  let count := w4 raw 40
  let inv (idx : E) := w8 (raw + idx * 8) 44
  let price (idx : E) := w8 (lit EscapeBasis.pay + idx * 8)
  let key := at_ e
  let numbers := at_ z + 32
  let status := w8 numbers 8
  .all [
    take a 114, blob b c, must 1620 (le 44 (at_ c)),
    checkKey "solana-squared.vk.scoring-dealer/v1" [(at_ a, 64), (at_ a + 64, 50)],
    checkState "solana-squared.scoring-dealer.state/v1" [(raw, at_ c), (at_ a + 64, 50)],
    must 1620 (le 2 count), must 1620 (le count 64), must 1620 (lt kind count), must 1620 (eq (at_ c) (44 + count * 8)),
    stateRoot, .call Crossing.fAccount, same 1621 32 rec_ (at_ a), must 1621 (eq (w8 rec_ 64) 5),
    take d 250, blob e f, take z 56, blob i j,
    framed "solana-squared.vk.partition/v4" [(at_ d, 50), (at_ d + 50, 200), (key, at_ f)], same 1622 32 (lit lanes) rec_ 0 32,
    framed "solana-squared.partition/v2" [(at_ z, 32), (numbers, 24), (at_ i, at_ j)], same 1622 32 (lit lanes) rec_ 0 128,
    must 1623 (le status 2), put v 0, Kit.when (eq status 1) (put v 1),
    EscapeBasis.prices key (at_ f) (at_ v) (w8 numbers 16), must 1623 (eq count (at_ EscapeBasis.legs)),
    put v debt, plus v (inv kind), put i 0, put sum 0,
    .loop (.all [
      must 1624 (le (inv (at_ i)) (at_ v)),
      EscapeBasis.part (at_ v - inv (at_ i)) (price (at_ i)) (at_ EscapeBasis.scale) t,
      plus sum (at_ t), put i (at_ i + 1)]) (lt (at_ i) count),
    must 1625 (le (at_ sum) port), EscapeBasis.part units (price kind) (at_ EscapeBasis.scale) due]

/-- Payer, run and data. Registry path then the valuation in Quote::read. -/
def price : Stm := .all [
  must 1626 (eq (at_ countAt) 3), ofPayer, must 1626 (eq (nd (nw 7)) (lit pricing)),
  stream 2 (acct 2), registered, take loadedAt 1, put loadedAt (w1 (at_ loadedAt)),
  .ite (eq (at_ loadedAt) 1) cover <| .ite (eq (at_ loadedAt) 2) ladder <|
    .ite (eq (at_ loadedAt) 3) venue (.all [must 1627 (eq (at_ loadedAt) 4), dealer]),
  endStream, must 1628 (ne (at_ due) 0), must 1628 (le (at_ due) port),
  must 1629 (eq (at_ due) (nd (nw 1))), setW 7 (lit redeeming)]

/-- The holder's and issuer's count names include the entire right key. The
issuer's cash count is shared by every kind. -/
def names (right who : E) : Stm := .all [
  putName 1 "SSQERITE",
  hash (nameAt_ 0) [(lit (nameAt 1), 8), (right, 32), (who, 32)],
  hash (nameAt_ 1) [(lit (nameAt 1), 8), (right, 32), (home, 32)],
  copy 32 (nameAt_ 2) home]

def charge (n held owed cash : E) : Stm :=
  let vault := keyAt 1
  let root := nrun + lit nRoot
  .all [
    put (mostAt 0) held, put (mostAt 1) owed, put (mostAt 2) cash,
    put xAmount (nd (nw 1)), shareFor (acct 6) vault root (keyAt 3),
    .unless (eq (at_ bSeen) 1) <| .all [
      countFor 2 (acct 9) vault root, put xAmount n,
      countFor 0 (acct 7) vault root, countFor 1 (acct 8) vault root],
    copy 32 nrun (lit bItem) nItem]

/-- The signer sees the public id, vault, root, payment and recipient in the
instruction. No partial payment of a public balance consumes its single id. -/
def publicCell : Stm := .all [
  endStream, signer 1632 (acct 4), pinnedVault (acct 5),
  framed "solana-squared.vk.signer/v1" [(acct 4 + lit aKey, 32)], same 1632 32 (lit lanes) (lit accountVk),
  must 1633 (eq (at_ balance) units), names vk (lit owner),
  same 1634 32 (dat dItem) (nameAt_ 0), copy 32 (lit bItem) (nameAt_ 0),
  charge units (at_ balance) debt port, become .skip]

/-- Resume with the normal unspent-block reader. It uses the space where the
quote was. Commit to the right and the three unit counts for the last call. -/
def note : Stm :=
  let k := at_ bKey
  let anchor := dat (dItem + 32)
  .all [
    take bKey keyLen, endStream, put qO k, .call fVk, same 1635 32 (lit lanes) (lit accountVk),
    must 1635 (eq (w8 k kAsset) (w8 vk)), must 1635 (eq (w8 k kShape) (lit startDepth)),
    must 1635 (eq (w8 k (kShape + 8)) (lit maxDepth)), need 1635 [eq (w1 k kTier) 1, eq (w1 k kTier) 2],
    nonzero 1636 32 (dat dItem), pins, same 1636 32 (lit bName) (keyAt 8),
    framedTo (lit qScope) "solana-squared.shielded-scope/v1" [(dat dPins, 32), (lit owner, 32)],
    framedTo (lit qBind) "solana-squared.frozen-right/v1" [(keyAt 1, 32), (lit qScope, 32), (keyAt 3, 32), (vk, 8), (nrun + lit (nw 0), 8)],
    zero 32 (lit bZero), put bZero (w8 vk), noteStatement anchor (dat dItem) units,
    copy 32 (lit base) vk, put (base + 32) units, put (base + 40) (at_ balance), put (base + 48) debt,
    hash (nrun + lit nClear) [(lit base, 56)], copy 32 nrun (lit owner) nItem,
    copy 32 (keyAt 4) (dat dPins) 0 32, copy 32 (keyAt 5) (dat dPins) 0 64, copy 32 (keyAt 11) (dat dPins) 0 136,
    copy 32 (keyAt 6) (lit pOut), copy 32 (keyAt 7) (dat dItem), copy 32 (keyAt 9) anchor,
    copy 32 (keyAt 10) (lit commitment), setW 0 port, setW 2 (w8 (dat dPins) 128),
    zero 32 nrun (nw 3), setW 7 (lit pState), .st .b1 nrun nShare 2]

/-- Payer, run, System, data. For a public cell add signer, vault, share,
holder count, debt count, port count. The note stream has the pool key last. -/
def redeem : Stm := .all [
  must 1630 (lt (lit (dItem + 64)) ixl),
  .ite (eq (w1 (dat dKind)) 2) (must 1630 (eq (at_ countAt) 10)) (must 1630 (eq (at_ countAt) 4)),
  ofPayer, isSystem 1630 (acct 2), must 1630 (eq (nd (nw 7)) (lit redeeming)),
  same 1630 32 (dat dVault) (keyAt 1),
  same 1630 32 (dat dRoot) nrun 0 nRoot, same 1630 32 (dat dTo) (keyAt 3),
  must 1630 (eq (w8 (dat dAmount)) (nd (nw 1))),
  stream (dItem + 64) (acct 3), stateRoot, .call Crossing.fAccount,
  must 1631 (eq (w8 rec_ 64) 5), differ 1631 32 rec_ home,
  copy 32 (lit owner) rec_, copy 32 (lit accountVk) rec_ 0 32, copy 32 (lit commitment) rec_ 0 128,
  cell (lit owner), put balance (w8 rec_ 128),
  must 1631 (le units (at_ balance)), must 1631 (le (at_ balance) debt),
  .ite (eq (w1 (dat dKind)) 2) publicCell note]

/-- Payer, run, verifier, stage, vault, System, share, holder count, debt
count and port count. No counters are reserved until the proof checks. -/
def certifyNote : Stm := .all [
  must 1637 (eq ixl 58), must 1637 (eq (at_ countAt) 10), ofPayer,
  must 1637 (eq (nd (nw 7)) (lit pWhole)), must 1637 (eq (w1 nrun nShare) 2),
  isSystem 1637 (acct 5), pinnedVault (acct 4), hash (lit tmp) [(ixd + 2, 56)],
  same 1638 32 (lit tmp) nrun 0 nClear, proof,
  names (ixd + 2) (nrun + lit nItem), copy 32 (lit bItem) (keyAt 7),
  charge (w8 ixd 34) (w8 ixd 42) (w8 ixd 50) (nd (nw 0)),
  become (.all [copy 32 nrun (acct 3) (aData + 40) aKey, copy 32 nrun (lit bReceipt) (aData + 72) 40])]

/-- The quote and the holder use the regular header, including the phase at
byte 9. Pricing and proof completion have short headers. -/
def handler : Stm := .all [
  must 1639 (le 2 ixl),
  .ite (eq (w1 ixd 1) 1) price <| .ite (eq (w1 ixd 1) 4) certifyNote <| .all [
    must 1639 (eq (w1 ixd 1) 0), must 1639 (lt (lit dKind) ixl),
    need 1639 [eq (w1 (dat dKind)) 0, eq (w1 (dat dKind)) 2, eq (w1 (dat dKind)) 3],
    .ite (eq (w1 (dat dKind)) 0) issue redeem]]
end SolanaLift.Shown.EscapeItem.Rights
