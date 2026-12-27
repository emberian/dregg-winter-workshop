-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Vault.Emitted

/-! Public openings too long for an instruction. The payer rents a buffer, writes the pieces and closes it after use.
`Crossing.brought` reads these bytes like any others. The opening is checked by the consuming instruction. -/

namespace SolanaLift.Shown.EscapeItem
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit

set_option autoImplicit false

def opBytes := 19
def bytesTag := "SSQEBYTS"
def bytesHeader := 40

/-- Accounts are the payer, buffer and System program. The salt selects the payer's buffer.
A nonempty piece carries its total size and offset. Zero size and no piece gives the rent back.
The header stays disjoint from all other program records, in particular receipts. -/
def buffer : Stm :=
  let a := acct 1
  let size := w4 ixd 9
  let off := w4 ixd 13
  let seeds : List (E × E) := [(lit (nameAt 0), 8), (acct 0 + lit aKey, 32), (ixd + 1, 8)]
  .all [
    must 1400 (eq (at_ countAt) 3), must 1400 (le 17 ixl), signer 1401 (acct 0), isSystem 1401 (acct 2),
    putName 0 bytesTag, must 1402 (le size (lit Crossing.maxData)),
    Crossing.ifOwned a
      (.all [findPda seeds, isPda 1403 a, must 1403 (le (lit bytesHeader) (w8 a aLen)),
        must 1403 (eq (w8 a aData) (.lit (word bytesTag))), same 1403 32 a (acct 0) (aData + 8) aKey])
      (.all [must 1404 (ne size 0), create (acct 0) a seeds (size + lit bytesHeader),
        .st .b8 a aData (.lit (word bytesTag)), copy 32 a (acct 0) (aData + 8) aKey]),
    .ite (eq size 0)
      (.all [must 1405 (eq ixl 17), must 1405 (eq off 0), close a (acct 0)])
      (.all [must 1406 (eq (w8 a aLen) (size + lit bytesHeader)), must 1406 (lt 17 ixl),
        must 1406 (le (off + (ixl - 17)) size), copyN (a + lit (aData + bytesHeader) + off) (ixd + 17) (ixl - 17)])]

end SolanaLift.Shown.EscapeItem
