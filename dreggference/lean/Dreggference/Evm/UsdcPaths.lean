-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymPack
import Dreggference.Evm.TokenCode

/-!
# The path of `transfer` in USDC on Base: the proxy and `FiatTokenV2_2`

As `EquityPaths`.
-/

namespace Dreggference.Evm.TokenPath
open Jaune Dreggference.Evm.Sym Dreggference.Evm.TokenCode
set_option autoImplicit false

/-- The words the trace of this path reads: where a branch goes, and what is copied or stored where. -/
def usdcProxySteps : Steps := hintSteps
  [(60, 1, 1), (97, 2, 32), (105, 1, 32)] 32

def usdcProxyCfg : Cfg := { features := features, selector := some 0xa9059cbb, cdsize := some 68, code := some usdcProxyTable }

def usdcProxyPath : Tree :=
  .charge 199 <|
  .sload (.lit 0x10d6a54a4754c8869d6886b5f5d7fbfa5b4522237ea5c60d11bc4e7a1ff9390b) <|
  .guard (.op2 .eq (.obs 48) (.load .init (.lit 0x10d6a54a4754c8869d6886b5f5d7fbfa5b4522237ea5c60d11bc4e7a1ff9390b))) true <|
  .charge 29 <|
  .guard (.op2 .eq (.obs 57) (.op2 .eq (.op2 .and (.lit 0xffffffffffffffffffffffffffffffffffffffff) (.env .caller)) (.op2 .and (.lit 0xffffffffffffffffffffffffffffffffffffffff) (.obs 48)))) true <|
  .charge 6 <|
  .guard (.op1 .iszero (.obs 57)) true <|
  .charge 65 <|
  .sload (.lit 0x7050c9e0f4ca769c69bd3a8ef740bc37934f8e2c036e5a723fd8ee048ed3f8c3) <|
  .guard (.op2 .eq (.obs 76) (.load .init (.lit 0x7050c9e0f4ca769c69bd3a8ef740bc37934f8e2c036e5a723fd8ee048ed3f8c3))) true <|
  .charge 58 <|
  .eff .gas [] [92] <|
  .call .delegatecall [(.obs 92), (.obs 76), (.lit 0), (.lit 68), (.lit 0), (.lit 0)] (.lit 96) (.cd (.lit 0) 0 68 .nil) 93 0 <|
  .eff .returndatasize [] [94] <|
  .charge 6 <|
  .guard (.op2 .eq (.obs 94) (.lit 32)) true <|
  .branch (.op2 .lt (.rdsize 93) (.lit 32)) (.invalid) <|
  .charge 18 <|
  .guard (.op1 .iszero (.obs 93)) false <|
  .charge 10 <|
  .eff .returndatasize [] [103] <|
  .charge 3 <|
  .guard (.op2 .eq (.obs 103) (.lit 32)) true <|
  .ret (.rd 93 0 32 .nil) 32

set_option maxRecDepth 100000 in
theorem usdcProxy_traced : ((trace usdcProxyCfg usdcProxyTable.getOp usdcProxyTable.jumpOk usdcProxySteps 900 .entry).toOption.map (Tree.pack 0)) =
    some usdcProxyPath := by
  decide +kernel

theorem usdcProxy_ordered : usdcProxyPath.ordered 0 = true := by decide +kernel

#assert_std_axioms usdcProxy_traced

/-- The words the trace of this path reads: where a branch goes, and what is copied or stored where. -/
def usdcImplSteps : Steps := hintSteps
  [(7, 1, 1), (92, 1, 1), (122, 1, 1), (152, 1, 1), (165, 1, 1), (171, 1, 1), (200, 1, 1), (239, 1, 1), (255, 1, 1), (284, 1, 1), (343, 1, 1), (360, 1, 1), (389, 1, 1)] 0

def usdcImplCfg : Cfg := { features := features, selector := some 0xa9059cbb, cdsize := some 68, code := some usdcImplTable }

def usdcImplPath : Tree :=
  .charge 29 <|
  .guard (.op1 .iszero (.env .callvalue)) true <|
  .charge 284 <|
  .sload (.lit 1) <|
  .guard (.op2 .eq (.obs 82) (.load .init (.lit 1))) true <|
  .charge 23 <|
  .guard (.op2 .eq (.obs 89) (.op2 .and (.lit 255) (.op2 .div (.obs 82) (.lit 0x10000000000000000000000000000000000000000)))) true <|
  .charge 6 <|
  .guard (.op1 .iszero (.obs 89)) true <|
  .charge 106 <|
  .guard (.op2 .eq (.obs 111) (.keccak (.cons (.op2 .and (.lit 0xffffffffffffffffffffffffffffffffffffffff) (.env .caller)) (.cons (.lit 9) .nil)))) true <|
  .sload (.obs 111) <|
  .guard (.op2 .eq (.obs 112) (.load .init (.obs 111))) true <|
  .charge 12 <|
  .guard (.op2 .eq (.obs 116) (.op2 .eq (.lit 1) (.op2 .shr (.lit 255) (.obs 112)))) true <|
  .charge 18 <|
  .guard (.op1 .iszero (.obs 116)) true <|
  .charge 38 <|
  .guard (.op2 .eq (.obs 131) (.op2 .and (.lit 0xffffffffffffffffffffffffffffffffffffffff) (.op2 .and (.arg (.lit 0) 4) (.lit 0xffffffffffffffffffffffffffffffffffffffff)))) true <|
  .charge 69 <|
  .guard (.op2 .eq (.obs 141) (.keccak (.cons (.obs 131) (.cons (.lit 9) .nil)))) true <|
  .sload (.obs 141) <|
  .guard (.op2 .eq (.obs 142) (.load .init (.obs 141))) true <|
  .charge 12 <|
  .guard (.op2 .eq (.obs 146) (.op2 .eq (.lit 1) (.op2 .shr (.lit 255) (.obs 142)))) true <|
  .charge 18 <|
  .guard (.op1 .iszero (.obs 146)) true <|
  .charge 46 <|
  .guard (.op2 .and (.env .caller) (.lit 0xffffffffffffffffffffffffffffffffffffffff)) true <|
  .charge 20 <|
  .guard (.op2 .eq (.obs 169) (.op2 .and (.op2 .and (.arg (.lit 0) 4) (.lit 0xffffffffffffffffffffffffffffffffffffffff)) (.lit 0xffffffffffffffffffffffffffffffffffffffff))) true <|
  .charge 3 <|
  .guard (.obs 169) true <|
  .charge 104 <|
  .guard (.op2 .eq (.obs 189) (.keccak (.cons (.op2 .and (.lit 0xffffffffffffffffffffffffffffffffffffffff) (.env .caller)) (.cons (.lit 9) .nil)))) true <|
  .sload (.obs 189) <|
  .guard (.op2 .eq (.obs 190) (.load .init (.obs 189))) true <|
  .charge 24 <|
  .guard (.op2 .eq (.obs 197) (.op2 .gt (.arg (.lit 0) 36) (.op2 .and (.lit 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (.obs 190)))) true <|
  .charge 6 <|
  .guard (.op1 .iszero (.obs 197)) true <|
  .charge 116 <|
  .guard (.op2 .eq (.obs 222) (.keccak (.cons (.op2 .and (.lit 0xffffffffffffffffffffffffffffffffffffffff) (.env .caller)) (.cons (.lit 9) .nil)))) true <|
  .sload (.obs 222) <|
  .guard (.op2 .eq (.obs 223) (.load .init (.obs 222))) true <|
  .charge 45 <|
  .guard (.op2 .eq (.obs 236) (.op2 .gt (.arg (.lit 0) 36) (.op2 .and (.lit 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (.obs 223)))) true <|
  .charge 6 <|
  .guard (.op1 .iszero (.obs 236)) true <|
  .charge 19 <|
  .guard (.op2 .eq (.obs 243) (.op2 .sub (.op2 .and (.lit 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (.obs 223)) (.arg (.lit 0) 36))) true <|
  .charge 36 <|
  .guard (.op2 .eq (.obs 253) (.op1 .iszero (.op2 .gt (.obs 243) (.lit 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)))) true <|
  .charge 3 <|
  .guard (.obs 253) true <|
  .charge 104 <|
  .guard (.op2 .eq (.obs 273) (.keccak (.cons (.op2 .and (.lit 0xffffffffffffffffffffffffffffffffffffffff) (.env .caller)) (.cons (.lit 9) .nil)))) true <|
  .sload (.obs 273) <|
  .guard (.op2 .eq (.obs 274) (.load .init (.obs 273))) true <|
  .charge 12 <|
  .guard (.op2 .eq (.obs 278) (.op2 .eq (.lit 1) (.op2 .shr (.lit 255) (.obs 274)))) true <|
  .charge 18 <|
  .guard (.op1 .iszero (.obs 278)) true <|
  .charge 92 <|
  .guard (.op2 .eq (.obs 299) (.keccak (.cons (.op2 .and (.env .caller) (.lit 0xffffffffffffffffffffffffffffffffffffffff)) (.cons (.lit 9) .nil)))) true <|
  .sstore (.obs 299) (.obs 243) <|
  .charge 45 <|
  .guard (.op2 .eq (.obs 313) (.op2 .and (.lit 0xffffffffffffffffffffffffffffffffffffffff) (.op2 .and (.arg (.lit 0) 4) (.lit 0xffffffffffffffffffffffffffffffffffffffff)))) true <|
  .charge 69 <|
  .guard (.op2 .eq (.obs 323) (.keccak (.cons (.obs 313) (.cons (.lit 9) .nil)))) true <|
  .sload (.obs 323) <|
  .guard (.op2 .eq (.obs 324) (.load (.write .init (.obs 299) (.obs 243)) (.obs 323))) true <|
  .charge 45 <|
  .guard (.op2 .eq (.obs 337) (.op2 .add (.arg (.lit 0) 36) (.op2 .and (.lit 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (.obs 324)))) true <|
  .charge 9 <|
  .guard (.op2 .eq (.obs 340) (.op2 .lt (.obs 337) (.op2 .and (.lit 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff) (.obs 324)))) true <|
  .charge 6 <|
  .guard (.op1 .iszero (.obs 340)) true <|
  .charge 56 <|
  .guard (.op2 .eq (.obs 358) (.op1 .iszero (.op2 .gt (.obs 337) (.lit 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)))) true <|
  .charge 3 <|
  .guard (.obs 358) true <|
  .charge 35 <|
  .guard (.op2 .eq (.obs 368) (.op2 .and (.lit 0xffffffffffffffffffffffffffffffffffffffff) (.op2 .and (.arg (.lit 0) 4) (.lit 0xffffffffffffffffffffffffffffffffffffffff)))) true <|
  .charge 69 <|
  .guard (.op2 .eq (.obs 378) (.keccak (.cons (.obs 368) (.cons (.lit 9) .nil)))) true <|
  .sload (.obs 378) <|
  .guard (.op2 .eq (.obs 379) (.load (.write .init (.obs 299) (.obs 243)) (.obs 378))) true <|
  .charge 12 <|
  .guard (.op2 .eq (.obs 383) (.op2 .eq (.lit 1) (.op2 .shr (.lit 255) (.obs 379)))) true <|
  .charge 18 <|
  .guard (.op1 .iszero (.obs 383)) true <|
  .charge 23 <|
  .guard (.op2 .eq (.obs 394) (.op2 .and (.op2 .and (.arg (.lit 0) 4) (.lit 0xffffffffffffffffffffffffffffffffffffffff)) (.lit 0xffffffffffffffffffffffffffffffffffffffff))) true <|
  .charge 69 <|
  .guard (.op2 .eq (.obs 404) (.keccak (.cons (.obs 394) (.cons (.lit 9) .nil)))) true <|
  .sstore (.obs 404) (.obs 337) <|
  .charge 18 <|
  .guard (.op2 .eq (.obs 410) (.op2 .and (.lit 0xffffffffffffffffffffffffffffffffffffffff) (.op2 .and (.arg (.lit 0) 4) (.lit 0xffffffffffffffffffffffffffffffffffffffff)))) true <|
  .charge 1826 <|
  .log [(.lit 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef), (.op2 .and (.lit 0xffffffffffffffffffffffffffffffffffffffff) (.env .caller)), (.obs 410)] (.cons (.arg (.lit 0) 36) .nil) <|
  .charge 91 <|
  .ret (.cons (.lit 1) .nil) 32

set_option maxRecDepth 100000 in
theorem usdcImpl_traced : ((trace usdcImplCfg usdcImplTable.getOp usdcImplTable.jumpOk usdcImplSteps 900 .entry).toOption.map (Tree.pack 0)) =
    some usdcImplPath := by
  decide +kernel

theorem usdcImpl_ordered : usdcImplPath.ordered 0 = true := by decide +kernel

#assert_std_axioms usdcImpl_traced

end Dreggference.Evm.TokenPath
