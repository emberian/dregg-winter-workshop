-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.TokenRule

/-!
# The rules of USDC on Base and of the stock tokens on Robinhood Chain

What each token's `transfer` reads, with the codes those chains have (`TokenCode`). `TokenLaws` proves
that this is enough.
-/

namespace Dreggference.Evm.TokenRule
open Jaune Dreggference.Evm.Sym Dreggference.Evm.Weth9 Dreggference.Evm.TokenCode Dreggference.Evm.TokenRun
set_option autoImplicit false

/-! ## USDC on Base -/

/-- `FiatTokenV2_2` on Base. -/
def usdcImplAddr : Address := Nat.toAddress 0x2ce6311ddae708829bc0784c967b7d77d19fd779

/-- USDC on Base, with the proxy's administrator `admin` and the word `pauser` that has the pauser's
address and the pause bit. -/
def usdc (admin pauser : Address) : Rule where
  code := usdcProxyCode
  base := 9
  fixed := [(usdcAdminAt, admin.toU256), (usdcImplAt, usdcImplAddr.toU256), (Nat.toU256 1, pauser.toU256)]
  others := [⟨usdcImplAddr, usdcImplCode, [], none⟩]
  frozen := true
  gas := 110000
  takes t := decide (t.src ≠ 0) && decide (t.dst ≠ 0) && decide (t.src ≠ admin)

/-! ## The stock tokens on Robinhood Chain -/

def beaconAddr : Address := Nat.toAddress 0xe10b6f6b275de231345c20d14ab812db62151b00
/-- The implementation all stock tokens share. -/
def equityImplAddr : Address := Nat.toAddress 0xb35490d6f9163de4f80d88dc75c3516eb64c5ae2

/-- A stock token whose multiplier was never set. -/
def equity : Rule where
  code := equityProxyCode
  base := 0x52c63247e1f47db19d5ce0460030c497f067ca4cebf71ba98eeadabe20bace00
  fixed := [(pausedAt, 0), (multiplierAt, 0), (nextMultiplierAt, 0), (multiplierTimeAt, 0)]
  others := [⟨beaconAddr, equityBeaconCode, [(Nat.toU256 1, equityImplAddr.toU256)], some 2⟩, ⟨equityImplAddr, equityImplCode, [], none⟩]
  frozen := false
  gas := 140000
  takes t := decide (t.src ≠ 0) && decide (t.dst ≠ 0) && decide (t.amt.toNat * 10 ^ 18 < 2 ^ 256 - 1)

end Dreggference.Evm.TokenRule
