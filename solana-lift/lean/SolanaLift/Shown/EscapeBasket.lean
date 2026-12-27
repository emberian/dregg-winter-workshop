-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.EscapeAside

/-! The root in the last 32 bytes of State::committed is of the entries that no longer wait.
Only Passed and Filled are eligible. Paying is an incomplete deposit. -/
namespace SolanaLift.Shown.EscapeItem.BasketOut
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Shown.Notes
open SolanaLift.Vault.Crossing (xAt xLeft xAmount)

set_option autoImplicit false

def op := 24

def take : Stm :=
  let h := at_ Out.oSaid
  let rn := w4 h 32
  let sn := w4 h 36
  let state := at_ Out.oNow
  let e := at_ Out.oCheck
  let count := w8 e 128
  let len := 136 + count * 16
  let a := at_ Out.oPort
  publicShare <| .all [
    Crossing.next 1460 Out.oSaid 40, must 1460 (le (rn + sn + 136) (at_ xLeft)), must 1460 (le 40 sn),
    put Out.oNow (at_ xAt + rn), put Out.oCheck (state + sn),
    framed "solana-squared.vk.basket-market/v1" [(h, 32), (at_ xAt, rn)], same 1461 32 (lit lanes) (lit Out.oVk),
    framed "solana-squared.basket-market/v1" [(state, sn)], same 1462 32 (lit lanes) (lit Out.oCm),
    must 1463 (le count 55), must 1463 (le (rn + sn + len) (at_ xLeft)),
    put xAt (e + len), put xLeft (at_ xLeft - (rn + sn + len)),
    asideLeaf (dat dSelector) e len, same 1464 32 (lit bCv) (e - 32),
    signer 1465 (acct 4), same 1465 32 e (acct 4) 0 aKey,
    .ite (eq (w8 e 120) 1)
      (.all [must 1466 (eq count 0), must 1466 (eq (w8 e 96) 0), must 1466 (eq (w8 e 104) 1), put xAmount (w8 e 112)])
      (.all [must 1466 (eq (w8 e 120) 2), must 1466 (ne count 0), put xAmount 0, put Out.oPort (e + 136),
        .loop (.all [
          .unless (ne (w8 a) 0) <| .all [must 1467 (lt (w8 a 8) limit), put xAmount (at_ xAmount + w8 a 8), must 1467 (lt (at_ xAmount) limit)],
          put Out.oPort (a + 16)]) (lt a (at_ xAt))]),
    namedShare "SSQEBASK" 32]

end SolanaLift.Shown.EscapeItem.BasketOut
