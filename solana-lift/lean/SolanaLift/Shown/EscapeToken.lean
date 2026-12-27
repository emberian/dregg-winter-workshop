-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.EscapeItemBase

/-!
# Lamports of a classic SPL Token account born in the ledger

The record stores the token quantity separately. The digest opens to the Token program,
a zero executable flag and 165 bytes with the quantity zeroed, as in TokenData.blocks.
The owner in those bytes must sign and is the only recipient. A marked account that
came from L1 uses the crossing program instead. No tokens move here.
-/

namespace SolanaLift.Shown.EscapeItem
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Shown.Notes SolanaLift.Shown.Notes.Leaving
open SolanaLift.Vault.Crossing (xAt xLeft zState zInbox)

set_option autoImplicit false

def opToken := 30

/-- The 32-byte Token program address and the normalized account follow the opening. -/
def tokenOwner (key : E) : Stm :=
  let p := at_ xAt
  .all [
    must 1350 (eq (at_ xLeft) 197), must 1350 (eq (w8 Crossing.rec_ 64) 2), allZero 1350 96 Crossing.rec_ 96,
    SealedQueue.isKey 1351 p 0 Life.tokenKey, allZero 1351 8 p 96,
    must 1351 (eq (w1 p 140) 1), allZero 1351 4 p 141,
    signer 1352 key, same 1352 32 p key 64 aKey, same 1352 32 p (dat dTo) 64 0,
    zero 8 (lit bZero), framed "solana-squared.account/v1" [(p, 32), (lit bZero, 1), (p + 32, 165)],
    same 1353 32 (lit lanes) Crossing.rec_ 0 32, lamports]

/-- With depth zero the accounts are payer, receipt, System program and signing owner.
Below, the normal buffer, share and ledger counts surround that owner as in 'below'. -/
def tokenAccount : Stm :=
  let deep := w1 (dat dDeep)
  .all [
    must 1270 (le (lit dOpening) ixl), must 1272 (eq (w1 (dat dBy)) (lit Out.kSelf)), nonzero 1272 32 (dat dTo),
    .ite (eq deep 0) (.all [
      must 1270 (eq (at_ countAt) 4), isSystem 1271 (acct 2),
      copy 32 (lit zState) (dat dRoot) 0, put zInbox (w8 (dat dInbox)), put xAt (dat dOpening), put xLeft (ixl - lit dOpening),
      .call Crossing.fAccount, tokenOwner (acct 3), zero 64 (lit Out.oVk),
      putName 1 "SSQEACCT", hash (lit bItem) [(lit (nameAt 1), 8), (lit Out.oKey, 32)]])
    (.all <| found (eq (at_ countAt) (deep + 6)) [] ++ [
      must 1273 (eq (at_ Out.dI) 0), tokenOwner (acct 4), belowItem, shared_ (acct 5)] ++
      (List.range mostBelow).map fun i => .unless (eq (at_ bSeen) 1) <| .unless (le deep (lit i)) (counted i (acct (6 + i)))),
    begun, become .skip]

end SolanaLift.Shown.EscapeItem
