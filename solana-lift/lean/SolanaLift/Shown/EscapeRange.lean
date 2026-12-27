-- SPDX-License-Identifier: AGPL-3.0-or-later
import SolanaLift.Shown.EscapeAside

/-! A range at the frozen price. The pool and growth tables are parallel chains.
Fees and principal are rounded down separately, as in a burn followed by collection. -/
namespace SolanaLift.Shown.EscapeItem.RangeOut
open Trjitt.Sbpf SolanaLift.Asm SolanaLift.Vault Kit
open SolanaLift.Shown.Notes
open SolanaLift.Vault.Crossing (xAt xLeft xAmount)

set_option autoImplicit false

def op := 23
def base := own + 15500
def row := base
def ticks := base + 8
def grows := base + 16
def start := base + 24
def upper := base + 40
def total := base + 56
def delta := base + 72
def hold := base + 88
def tmp := base + 96
def checkRoot := base + 128
def first := base + 160
def second := base + 192
def head := at_ Out.oSaid
def r := at_ row

/-- Unsigned 128-bit comparison, low limb first in memory. -/
def smaller (a b : E) (yes no : Stm) : Stm :=
  .ite (lt (w8 a 8) (w8 b 8)) yes <| .ite (lt (w8 b 8) (w8 a 8)) no <| .ite (lt (w8 a) (w8 b)) yes no

def addGrowth : Stm :=
  let g := at_ grows
  .all [
    must 1430 (le (w8 g 8) (.lit 0xffffffffffffffff - at_ (total + 8))),
    put (total + 8) (at_ (total + 8) + w8 g 8), put total (at_ total + w8 g),
    .unless (le (w8 g) (at_ total)) <| .all [put (total + 8) (at_ (total + 8) + 1), must 1430 (ne (at_ (total + 8)) 0)]]

/-- Add floor(liquidity * (a-b) / 2^64). The low half of the first product
is discarded, the high half of the second must be zero. -/
def part (a b : E) : Stm := .all [
  smaller a b (.refuse 1431) .skip, put delta (w8 a - w8 b), put (delta + 8) (w8 a 8 - w8 b 8),
  .unless (le (w8 b) (w8 a)) (put (delta + 8) (at_ (delta + 8) - 1)),
  product (at_ delta) (w8 r 40), put hold (at_ uHi),
  product (at_ (delta + 8)) (w8 r 40), must 1432 (eq (at_ uHi) 0),
  must 1432 (lt (at_ uLo) limit), must 1432 (lt (at_ hold) limit),
  put hold (at_ hold + at_ uLo), must 1432 (lt (at_ hold) limit),
  put xAmount (at_ xAmount + at_ hold), must 1432 (lt (at_ xAmount) limit)]

def live : Stm :=
  let n := w8 head 120
  let m := w8 head 96
  let i := w8 head 104
  let p := head + 192
  let t := at_ ticks
  let g := at_ grows
  let g0 := at_ start
  let lo := r + 64
  let hi := r + 80
  .all [
    must 1433 (lt i m), must 1433 (le m 256), must 1433 (le 2 n), must 1433 (le n 514),
    must 1433 (eq (at_ xLeft) (n * 64 + m * 128)),
    put ticks (at_ xAt), put start (t + n * 32), put grows g0, put row (t + n * 64 + i * 128),
    -- The two parallel chains. Sum growth only on [lower,upper).
    copy 16 (lit upper) p, smaller hi p (copy 16 (lit upper) hi) .skip,
    smaller (lit upper) lo (copy 16 (lit upper) lo) .skip,
    zero 16 (lit total), zero 32 (lit first), zero 32 (lit second),
    .loop (.all [
      allZero 1433 16 g 16, compress fPermute (lit first) (lit first) t, compress fPermute (lit second) (lit second) g,
      smaller t lo .skip (smaller t hi addGrowth .skip), put ticks (t + 32), put grows (g + 32)]) (lt t g0),
    compress fPermute (lit checkRoot) (head + 160) p,
    compress fPermute (lit checkRoot) (lit checkRoot) (lit first),
    zero 32 (lit tmp), put tmp (.lit (word "clm-pool")), compress fPermute (lit checkRoot) (lit checkRoot) (lit tmp),
    compress fPermute (lit checkRoot) (lit checkRoot) (lit second),
    chainBlocks first g (m * 4), copy 32 (lit second) head 0 128,
    put xAmount (w8 r 48), must 1432 (lt (at_ xAmount) limit),
    part (lit upper) lo, part (lit total) (r + 96)]

/-- Beside the active list the pool keeps closed positions with uncollected debt. -/
def aside : Stm := .all [
  Crossing.next 1434 row 128, must 1434 (eq (w8 r 40) 0),
  asideLeaf (dat dSelector) r 128, copy 32 (lit second) (lit bCv),
  copy 32 (lit first) head 0 128, copy 32 (lit checkRoot) head 0 160, put xAmount (w8 r 48)]

def take : Stm := publicShare <| .all [
  Crossing.next 1435 Out.oSaid 224, framed "solana-squared.vk.fissioned-clmm/v1" [(head, 48), (head + 48, 40)],
  same 1435 32 (lit lanes) (lit Out.oVk), must 1435 (le (w8 head 88) 1),
  .ite (eq (w8 head 88) 0) live aside,
  zero 32 (lit tmp), put tmp (w8 head 112), put (tmp + 8) (w8 head 96),
  compress fPermute (lit first) (lit first) (lit tmp), compress fPermute (lit first) (lit first) (lit second),
  compress fPermute (lit checkRoot) (lit checkRoot) (lit first),
  zero 32 (lit tmp), put tmp (.lit (word "clm-rngs")), compress fPermute (lit checkRoot) (lit checkRoot) (lit tmp),
  same 1436 32 (lit checkRoot) (lit Out.oCm), must 1437 (eq (w8 r 32) (w8 (dat dSelector))),
  signer 1438 (acct 4), same 1438 32 r (acct 4) 0 aKey, namedShare "SSQERANG"]

end SolanaLift.Shown.EscapeItem.RangeOut
