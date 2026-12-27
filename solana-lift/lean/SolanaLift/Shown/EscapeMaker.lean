-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.EscapeShare

/-! The lamports of a resting quote, by slot. See `FrozenMaker.Due` and `Lob.ownBlocks`. -/
namespace SolanaLift.Shown.EscapeItem
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Shown.Notes
open SolanaLift.Vault.Crossing (xAt xLeft xAmount rec_)

set_option autoImplicit false

def opMaker := 17

/-- Long division of the full 128-bit product. Before each shift the remainder is below
one million. A bid escrows the ceiling even if only a fraction of a lamport is left. -/
def bidCost (price qty : E) : Stm := .all [
  product price qty, must 1420 (lt (at_ uHi) 1000000), put sRem (at_ uHi), put sBit 64,
  .loop (.all [
    put sRem (.bin .lsh (at_ sRem) 1 + .bin .rsh (at_ uLo) 63), put uLo (.bin .lsh (at_ uLo) 1),
    .unless (lt (at_ sRem) 1000000) <| .all [put sRem (at_ sRem - 1000000), put uLo (at_ uLo + 1)],
    put sBit (at_ sBit - 1)]) (ne (at_ sBit) 0),
  must 1420 (lt (at_ uLo) limit), put xAmount (at_ uLo),
  .unless (eq (at_ sRem) 0) (put xAmount (at_ xAmount + 1)), must 1420 (lt (at_ xAmount) limit)]

/-- Two openings at one root, the book program digest, fee terms and asset,
18 state blocks, then the ring of 50-byte ledger addresses. -/
def maker : Stm :=
  let key := at_ Out.oSaid
  let slot := at_ Out.oNow
  let ring := at_ xAt
  let size := at_ xLeft
  publicShare <| .all [
    ledgerSigner, Crossing.next 1421 Out.oSaid (88 + 18 * 32),
    must 1421 (eq (.bin .mod size 50) 0),
    framed "solana-squared.vk.fissioned-orderbook/v1" [(key, 48), (key + 48, 40), (ring, size)],
    same 1422 32 (lit lanes) (lit Out.oVk),
    chainBlocks Out.oLeg (key + 88) 18, same 1423 32 (lit Out.oLeg) (lit Out.oCm),
    allZero 1423 16 key 128, must 1423 (eq (w8 key 144) (.lit (word "lob-book"))),
    must 1424 (lt (w8 (dat dSelector)) 8), put Out.oNow (key + 152 + w8 (dat dSelector) * 64),
    must 1425 (ne (w8 slot) 0), must 1425 (le (w8 slot) (.bin .div size 50)),
    put Out.oCheck (ring + (w8 slot - 1) * 50), same 1426 32 (at_ Out.oCheck) rec_, allZero 1426 18 (at_ Out.oCheck) 32,
    allZero 1427 24 slot 40,
    .ite (eq (.bin .and (w8 slot 24) 1) 1) (put xAmount (w8 slot 32)) (bidCost (w8 slot 8) (w8 slot 16)),
    namedShare "SSQELOBS"]

end SolanaLift.Shown.EscapeItem
