-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.EscapeShare

/-! Reopen an entry of `panzk_unimodular_clearing::Aside` in the trie used by shielded accounts.
Its name is zero-extended to 50 bytes. The value includes every byte written by `Thing::write`. -/
namespace SolanaLift.Shown.EscapeItem
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Shown.Notes
open SolanaLift.Vault.Crossing (xAt xLeft)

set_option autoImplicit false

/-- One BLAKE3 chunk. The entry can span several compression blocks. Siblings are root first. -/
def asideLeaf (key body len : E) : Stm := .all [
  must 1450 (le 57 len), must 1450 (le len 1016),
  blake58 "SSQPLACE" (copy 32 (lit bMsg) key 8), copy 32 (lit qPl) (lit bCv), put mP (lit qPl),
  put bMsg (.lit (word "SSQVALUE")), copy 56 (lit bMsg) body 8, blakeStart, blakeBlock 0 64 1,
  put Out.oFrom (body + 56), put Out.oTill (len - 56),
  .unless (le (at_ Out.oTill) 64) <| .loop (.all [
    copy 64 (lit bMsg) (at_ Out.oFrom), blakeBlock 0 64 0, put Out.oFrom (at_ Out.oFrom + 64),
    put Out.oTill (at_ Out.oTill - 64)]) (lt 64 (at_ Out.oTill)),
  zero 64 (lit bMsg), copyN (lit bMsg) (at_ Out.oFrom) (at_ Out.oTill), put bAt (lit bMsg), put bLen (at_ Out.oTill), put bFlags 10, .call fBlake,
  entry (lit qPl) (lit bCv), must 1451 (eq (.bin .mod (at_ xLeft) 32) 0), must 1451 (le (at_ xLeft) 8192),
  put mAll (.bin .rsh (at_ xLeft) 5), put mB (at_ xAt), .call fMapRoot]

end SolanaLift.Shown.EscapeItem
