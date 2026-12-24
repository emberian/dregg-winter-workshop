-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.TokenProgram

/-!
# Token accounts that go down to a vault's instance and come home

`solana_squared_sbf::program::token`, `PanZk.Zkvm.TokenHomes`. A token program has them, so an account stays at its address, empty and the vault's, and its tokens wait in the vault's reserve of the mint.
`send` is `TAKE` and `SEAL` at once (`Step.leave`): the shell has the account as it was, and the entry the lamports that a token account needs, which who pays lends. `LAND` tells the shell what the account
is below when it comes home, as it does for any other; `fetch` gives its owner the account again and the tokens that the shell says.
-/

namespace SolanaLift.Vault.Tokens
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit Crossing

set_option autoImplicit false

def opSend := 77
def opFetch := 78

def tokenLen := 165
def mintLen := 82

/-- Fields of a token account, and a kind of authority over one. -/
def tkMint := 0
def tkOwner := 32
def tkAmount := 64
def tkDelegate := 72
def tkState := 108
def tkNative := 109
def tkCloser := 129
def aOwns := 2
def aCloses := 3

def yOwner := own + 1040
def yMint := own + 1048
def yReserve := own + 1056
def yWhich := own + 1064
def yAmount := own + 1072
def yLent := own + 1080
/-- The account's bytes, or those in its shell. -/
def yAt := own + 1088

def reserve : E := at_ yReserve

/-- Which of the two token programs has the 32 bytes at `a`, `o`: 1 or 2. -/
def whichOf (r : Nat) (a : E) (o : Nat) : Stm := put yWhich 0 ++ (.all <| tokenKeys.zipIdx.map fun (k, j) =>
  let d (i : Nat) : E := .bin .xor (w8 a (o + 8 * i)) (.lit (k.getD i 0))
  .unless (ne (.bin .or (.bin .or (d 0) (d 1)) (.bin .or (d 2) (d 3))) 0) (put yWhich (lit (j + 1)))) ++ must r (ne (at_ yWhich) 0)

/-- What is done with the one of the two that it is. -/
def byWhich (s : List UInt64 → Stm) : Stm := .all <| tokenKeys.zipIdx.map fun (k, j) => .unless (ne (at_ yWhich) (lit (j + 1))) (s k)

/-- The account at `a` is a token account whose tokens are its owner's alone: it is open, holds no lamports for tokens, and nobody else may spend or close it (`TokenAccount::leaves`). -/
def unbound (r : Nat) (a : E) : Stm := .all [
  must r (eq (w8 a aLen) (lit tokenLen)), must (r + 1) (eq (w1 a (aData + tkState)) 1), must (r + 2) (eq (w4 a (aData + tkNative)) 0), must (r + 3) (eq (w4 a (aData + tkDelegate)) 0),
  must (r + 4) (eq (w4 a (aData + tkCloser)) 0)]

/-- The mint's reserve in the vault: `yMint` points at the mint's address. -/
def reserveSeeds : List (E × E) := [(lit (nameAt 0), 8), (vault + lit aKey, 32), (at_ yMint, 32)]

/-- The account at `key` is the vault's next entry, with `yLent` lamports, which who pays has yet to send; its shell says that it is away. -/
def departs : Stm := .all [
  put xMark (field vault vDeposits),
  marked (at_ xMark) (shell + lit (sf sOwner)) (shell + lit (sf sData)) (w8 shell aLen - lit sData), copy 32 (lit xDigest) (lit lanes),
  put ePayer (at_ xPayer), put eVault vault, put eRecord (at_ xRecord), put eAmount (at_ yLent), copy 32 (lit eTo) key 0 aKey, zero 18 (lit eTo) 32,
  copy 32 (lit eBack) shell 0 aKey, put eKind (lit kAccount), copy 32 (lit eWhat) (lit xDigest),
  put eMessage (lit xDigest), put eMessageLen 32, .call fEnqueue,
  .st .b8 shell (sf sMark) (at_ xMark), .st .b1 shell (sf sPhase) (lit pAway)]

/-- What `send` has the token program do: the new reserve, the tokens into it, and the account to the vault. -/
def sendNew : Stm := byWhich fun k => newAccount k reserve (acct 7) (vault + lit aKey)
def sendPay : Stm := .unless (eq (at_ yAmount) 0) <| byWhich fun k => tokenBy k tTransfer key reserve (at_ yOwner) (at_ yAmount) false
def sendGive : Stm := byWhich fun k => authority k key (at_ yOwner) aOwns (vault + lit aKey) false

/-- Pairs of the accounts of `send` that are never one. Who owns the account may pay for it, and may be the account or the mint. -/
def sendApart : List (Nat × Nat) :=
  [(0, 2), (0, 3), (0, 4), (0, 5), (0, 7), (0, 8), (2, 3), (2, 4), (2, 5), (2, 7), (2, 8), (3, 4), (3, 5), (3, 7), (3, 8), (4, 5), (4, 7), (4, 8), (5, 7), (5, 8), (7, 8), (1, 3), (1, 4), (1, 5), (1, 8)]

/-- Accounts: the token account, its owner (signer), payer (signer), shell, vault, the record of the deposit, System program, mint, the mint's reserve, token program. The payer lends the account the
lamports that it has below, for its own cannot leave it. -/
def send : Stm := .all [
  must 700 (eq (at_ countAt) (lit 10)), apart 701 sendApart, must 702 (eq ixl 1),
  put xKey (acct 0), put yOwner (acct 1), put xPayer (acct 2), put xShell (acct 3), put xVault (acct 4), put xRecord (acct 5), put yReserve (acct 8), put yMint (acct 7 + lit aKey),
  isSystem 703 (acct 6), isLive vault,
  -- Who reads a vault of entries alone has Solana's instructions, and an account's bytes are in none of them.
  must 704 (ne (w1 vault (aData + vEntries)) 1),
  whichOf 705 key aOwner, same 706 32 (acct 9) key aKey aOwner, notOurs 707 key,
  unbound 710 key, signer 715 (at_ yOwner), same 716 32 (at_ yOwner) key aKey (aData + tkOwner),
  same 717 32 (acct 7) key aKey (aData + tkMint), same 718 32 (acct 7) key aOwner aOwner, must 719 (eq (w8 (acct 7) aLen) (lit mintLen)),
  -- The reserve is there, or is made: who sends the first account of a mint pays for all that come after.
  putName 0 "SSQRESRV", put xNeed 1,
  (let d (i : Nat) : E := .bin .xor (w8 reserve (aOwner + 8 * i)) (w8 key (aOwner + 8 * i))
   .unless (ne (.bin .or (.bin .or (d 0) (d 1)) (.bin .or (d 2) (d 3))) 0) <| put xNeed 0),
  .unless (ne (at_ xNeed) 0) <| .all [notOurs 720 reserve, findPda reserveSeeds, isPda 721 reserve],
  .unless (ne (at_ xNeed) 1) <| .all [
    allZero 708 32 reserve aOwner, create (at_ xPayer) reserve reserveSeeds (lit tokenLen), copy 32 reserve key aOwner aOwner, must 722 (eq (w8 reserve aLen) (lit tokenLen)),
    sendNew],
  copied,
  put yAmount (w8 key (aData + tkAmount)),
  sendPay, sendGive,
  -- Nobody has a say over it now but the vault, and it is empty.
  unbound 723 key, same 728 32 key vault (aData + tkOwner) aKey, same 729 32 key shell (aData + tkMint) (sf (sData + tkMint)), must 730 (eq (w8 key (aData + tkAmount)) 0),
  rent, put yLent (least (lit tokenLen)), .st .b8 shell (sf sGrowth) (at_ yLent),
  departs, transfer (at_ xPayer) vault (at_ yLent)]

def fetchApart : List (Nat × Nat) := [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

/-- A token account that is home is its owner's again, with its tokens. Anybody's call; it fails while the mint's authority has the account or the reserve frozen, and waits. Accounts: the token account,
shell, who paid for the shell, vault, the mint's reserve, token program. -/
def fetch : Stm :=
  let t (o : Nat) : Nat := sf (sData + o)
  .all [
    must 740 (eq (at_ countAt) (lit 6)), apart 741 fetchApart, must 742 (eq ixl 1),
    put xKey (acct 0), put xShell (acct 1), put xPayer (acct 2), put xVault (acct 3), put yReserve (acct 4),
    isVault vault, isShell, inPhase 743 pHome, whichOf 744 shell (sf sOwner), same 745 32 (acct 5) shell aKey (sf sOwner), same 746 32 (at_ xPayer) shell aKey (sf sPayer), ofVault,
    must 747 (eq (w8 shell aLen) (lit (sData + tokenLen))),
    -- Both are token accounts, which a token program alone writes.
    notOurs 748 key, notOurs 749 reserve, same 750 32 reserve shell aOwner (sf sOwner),
    putName 0 "SSQRESRV", put yMint (shell + lit (t tkMint)), findPda reserveSeeds, isPda 751 reserve,
    put yAmount (w8 shell (t tkAmount)),
    .unless (eq (at_ yAmount) 0) <| byWhich fun k => tokenBy k tTransfer reserve key vault (at_ yAmount) true,
    .unless (eq (w4 shell (t tkCloser)) 0) <| byWhich fun k => authority k key vault aCloses (shell + lit (t (tkCloser + 4))) true,
    byWhich fun k => authority k key vault aOwns (shell + lit (t tkOwner)) true,
    -- What it got below beyond what the payer lent it is its own.
    put yLent 0, .unless (le (w8 shell (sf sLander)) (w8 shell (sf sGrowth))) <| put yLent (w8 shell (sf sLander) - w8 shell (sf sGrowth)),
    debit 752 shell (at_ yLent), credit 753 key (at_ yLent), close shell (at_ xPayer)]

/-- None of these words is one that the handlers of `Crossing` or the queue use, nor where the token program's address goes. -/
example : [yOwner, yMint, yReserve, yWhich, yAmount, yLent, yAt].all (fun x => tokenAt + 32 ≤ x ∨ x + 8 ≤ tokenAt) = true := by decide

end SolanaLift.Vault.Tokens
