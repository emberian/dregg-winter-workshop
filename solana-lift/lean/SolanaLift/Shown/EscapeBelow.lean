-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.EscapeItemBase

/-!
# Out of a ledger below: by steps, and home

`EscapeItem.below` takes an account of a ledger inside the vault's that leaves whole. Two kinds do not leave by one signature:

* **A treasury, and an account under a book's key**, leave by steps, as they do from the vault's own ledger (`EscapeItem.step`): each is an update or a proof that goes on from the one before, and the holder says which is the last. What is signed or
  proved names the ledger that the account is in and not the vault. `belowSteps` begins such a run, `belowStep` adds to it, and when the last step is there `belowCertify`, by whoever began it, counts the sum at every ledger on the way and makes the
  receipt.
* **The account of a Solana program that came down and went on into a ledger inside** goes to its own address, whoever asks (`home`). Each ledger that it left has a record that says where it went (`Crossing.down`): the program's word by which the
  ledger below has the account at all. Without that chain from the vault's ledger there is no receipt, so a ledger cannot make up the account of a program. `crossing.so` lands it by `CleanCrossing.escapeBelow`.

**A run of these is no run of the vault's own ledger.** It has another name (`sTag`), so `EscapeItem.step` does not take it: that one would make a receipt without the count, and what an account of a ledger below takes is out of what is held for all
that are in it.
-/

namespace SolanaLift.Shown.EscapeItem
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Shown.Notes SolanaLift.Shown.Notes.Leaving
open SolanaLift.Vault.Crossing (xAt xLeft xFrom xBytes xLen xKey xVault xAmount xOwner brought zState zInbox)

set_option autoImplicit false

def opBelowSteps := 20
def opBelowHome := 21
def opBelowStep := 28
def opBelowCertify := 29

/-! ## By steps -/

/-- What a run keeps of the way: the name of each ledger, what the one above holds for it, and how many there are. The word that says what a note's run reads next says here that the last step was. -/
def nName (i : Nat) : Nat := nk (if i < 2 then 6 + i else 9)
def nMost (i : Nat) : Nat := nClear + 8 * i
def nDeep := nw 6
def nPhase := nw 7

/-- The names, and what is held, are where nothing else of the run is. -/
example : (List.range mostBelow).all (fun i => ![1, 2, 3, 4, 5, 8].contains ((nName i - nk 0) / 32) && nMost i + 8 ≤ nShare && nk 10 + 32 ≤ nMost i) = true ∧ ((List.range mostBelow).map nName).Nodup ∧ nShare < aData + nLen := by decide

/-- For the ledger number `i` on the way, where there are so many. -/
def onWay (deep : E) (s : Nat → Stm) : List Stm := (List.range mostBelow).map fun i => .unless (le deep (lit i)) (s i)

/-- Data: as `below`'s, for a treasury or an account under a book's key, which shows nothing yet. Accounts: payer (signer), the run, System program, the account that has what is not in the instruction. -/
def belowSteps : Stm :=
  let by_ := at_ Out.oKind
  let deep : E := w1 (dat dDeep)
  .all <| found (eq (at_ countAt) 4) [must 1272 (.mk .ge by_ (lit Out.kTreasury)), must 1272 (le by_ (lit Out.kProved))] ++ [
    put Out.oSlot (w8 (at_ Crossing.zOpening) 80),
    .ite (eq (at_ Out.dI) 0) (.all [Out.account, put Out.oNonce (w8 Crossing.rec_ 72)]) (unmade (at_ Out.dI)), must 1273 (eq (at_ xLeft) 0),
    belowItem, begunAs sTag,
    .st .b8 nrun (nw 5) by_, .st .b8 nrun (nw 2) (at_ Out.oNonce), .st .b8 nrun (nw 4) (at_ Out.oSlot), .st .b8 nrun nDeep deep] ++
    onWay deep fun i => .all [copy 32 nrun (nameAt_ i) (nName i), .st .b8 nrun (nMost i) (at_ (mostAt i))]

/-- One step of such a run, as `step` is one of the others: what is signed or proved names the last ledger on the way. -/
def belowStep : Stm := stepAs sTag
  (.all <| must 1296 (ne (nd nPhase) (lit pWhole)) :: (List.range mostBelow).map fun i => .unless (ne (nd nDeep) (lit (i + 1))) (copy 32 (lit Out.oName) nrun 0 (nName i)))
  (.st .b8 nrun nPhase (lit pWhole))

/-- The run whose last step was is a receipt, once the sum is counted. Accounts: the run's payer (signer), the run, System program, the share's record, and the count of each ledger on the way, the vault's first. -/
def belowCertify : Stm :=
  let deep := nd nDeep
  let v := nrun + lit (nk 1)
  let root := nrun + lit nRoot
  .all <| [
    must 1297 (eq ixl 1), must 1297 (.mk .ge (at_ countAt) 5), signer 1291 (acct 0), put bRun (acct 1), owned 1292 nrun, must 1292 (eq (w8 nrun aLen) (lit nLen)), must 1292 (eq (w8 nrun aData) (.lit (word sTag))),
    same 1293 32 nrun (acct 0) (nk 0) aKey, must 1298 (eq (nd nPhase) (lit pWhole)), must 1297 (eq (at_ countAt) (deep + 4)), isSystem 1271 (acct 2),
    copy 32 (lit bItem) nrun 0 nItem, put xAmount (nd (nw 1))] ++
    onWay deep (fun i => .all [copy 32 (nameAt_ i) nrun 0 (nName i), put (mostAt i) (nd (nMost i))]) ++
    [shareFor (acct 3) v root (nrun + lit (nk 3))] ++
    onWay deep (fun i => .unless (eq (at_ bSeen) 1) <| countFor i (acct (4 + i)) v root) ++
    [become .skip]

/-! ## Home from below -/

/-- The number that the account left L1 under, what it left a ledger for, and the digest that the ledger which is open has of it. -/
def bMark := b0 + 760
def bAway := b0 + 768
def bX := b0 + 776
/-- Ledgers that an account is followed into in one transaction: each is two openings more, and one has units for five. -/
def mostHome := 2

/-- The account that goes home is in the ledger that is open, a Solana account's record at its address. -/
def there : Stm := .all [
  .call Crossing.fAccount, same 1280 32 Crossing.rec_ (dat dTo), must 1279 (eq (w8 Crossing.rec_ 64) 1), allZero 1279 112 Crossing.rec_ 80, copy 32 (lit bX) Crossing.rec_ 0 32]

/-- Into the ledger that it went on into: the record here is nobody's any more, and says which ledger, whose program's the account was and what it left with. -/
def followed (i : Nat) : Stm := .all [
  Crossing.next 1346 bAway 96, Crossing.marked (at_ bMark) (lit Crossing.belowAt) (at_ bAway) 96, same 1347 32 (lit lanes) (lit bX),
  into i, same 1348 32 Crossing.rec_ (at_ bAway), there]

/-- The data after who is paid, which is the account's own address: how many ledgers down it is; then, in itself after a 0 or in the fourth account after a 1, the number that it left L1 under, the opening of its record, for each ledger on the way
what the account left with, the opening of the ledger's record, the two digests that its key is of, how many entries it had taken in and the opening of the account's record there; whose the account is, and its bytes.
Accounts: payer (signer), the receipt, System program, that account, the share's record, and the count of each ledger on the way, the vault's first. Lamports that somebody sent to the address in a ledger that it had left are not among these. -/
def home : Stm :=
  let deep : E := w1 (dat dDeep)
  let to (i : Nat) (s : Stm) : Stm := .unless (le deep (lit i)) s
  .all <| [
    must 1270 (le (lit (dDeep + 2)) ixl), must 1340 (ne deep 0), must 1340 (le deep (lit mostHome)), must 1270 (eq (at_ countAt) (deep + 5)), isSystem 1271 (acct 2),
    put xFrom (acct 3), put xAt (dat (dDeep + 1)), put xLeft (ixl - lit (dDeep + 1)), brought, put xAt (at_ xBytes), put xLeft (at_ xLen),
    copy 32 (lit zState) (dat dRoot) 0, put zInbox (w8 (dat dInbox)), copy 32 (lit Out.oName) (dat dVault),
    putText Crossing.belowAt "SolanaSquared account gone below", putText Crossing.bridgeAt "SolanaSquared bridge program v1.",
    Crossing.next 1346 bMark 8, put bMark (w8 (at_ bMark)), there] ++
    (List.range mostHome).map (fun i => to i (followed i)) ++ [
    lamports, Crossing.next 1346 xOwner 32, differ 1281 32 (at_ xOwner) (lit Crossing.belowAt), differ 1281 32 (at_ xOwner) (lit Crossing.bridgeAt),
    Crossing.marked (at_ bMark) (at_ xOwner) (at_ xAt) (at_ xLeft), same 1282 32 (lit lanes) (lit bX),
    putName 1 "SSQEBELG", hash (lit bItem) [(lit (nameAt 1), 8), (lit Out.oName, 32), (lit Out.oKey, 32), (lit bX, 32)], shared_ (acct 4)] ++
    (List.range mostHome).map (fun i => .unless (eq (at_ bSeen) 1) <| to i (counted i (acct (5 + i)))) ++ [
    zero 64 (lit Out.oVk), begun, become .skip]

example : bSeen + 8 ≤ bMark ∧ mostHome ≤ mostBelow := by decide

end SolanaLift.Shown.EscapeItem
