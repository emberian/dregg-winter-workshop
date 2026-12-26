-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymPack
import Dreggference.Evm.TokenCode

/-!
# The path of `transfer` in the implementation of the stock tokens on Robinhood Chain

As `EquityPaths`: it asks the beacon `paused()` and `isBlocked` of both parties, moves the two balances,
and reads the multiplier for its second log.
-/

namespace Dreggference.Evm.TokenPath
open Jaune Dreggference.Evm.Sym Dreggference.Evm.TokenCode
set_option autoImplicit false

/-- The words the trace of this path reads: where a branch goes, and what is copied or stored where. -/
def equityImplSteps : Steps := hintSteps
  [(7, 1, 1), (67, 1, 1), (86, 1, 1), (179, 1, 1), (217, 1, 1), (227, 1, 1), (244, 1, 1), (252, 0, 160), (264, 0, 164), (285, 2, 160), (285, 3, 36), (285, 4, 160), (290, 1, 1), (328, 1, 1), (331, 0, 160), (338, 1, 1), (349, 1, 1), (358, 0, 192), (370, 0, 196), (387, 2, 192), (387, 3, 36), (387, 4, 192), (392, 1, 1), (430, 1, 1), (433, 0, 192), (440, 1, 1), (451, 1, 1), (476, 1, 1), (486, 1, 1), (521, 1, 1), (547, 1, 1), (582, 1, 1), (630, 0, 224), (642, 0, 224), (642, 1, 32), (704, 1, 1), (798, 0, 224), (805, 0, 256), (813, 0, 224), (813, 1, 64), (848, 0, 224), (858, 0, 224), (858, 1, 32)] 32

def equityImplCfg : Cfg := { features := features, selector := some 0xa9059cbb, cdsize := some 68, code := some equityImplTable }

def equityImplPath : Tree :=
  .charge 29 <|
  .guard (.op1 .iszero (.env .callvalue)) true <|
  .charge 224 <|
  .guard (.op2 .eq (.obs 65) (.op1 .iszero (.op2 .slt (.lit 64) (.lit 64)))) true <|
  .charge 3 <|
  .guard (.obs 65) true <|
  .charge 50 <|
  .guard (.op2 .eq (.obs 80) (.op2 .sub (.op2 .shl (.lit 160) (.lit 1)) (.lit 1))) true <|
  .charge 12 <|
  .guard (.op2 .eq (.obs 84) (.op2 .eq (.arg (.lit 0) 4) (.op2 .and (.arg (.lit 0) 4) (.obs 80)))) true <|
  .charge 3 <|
  .guard (.obs 84) true <|
  .charge 128 <|
  .sload (.lit 0x8d25ea8ee309999a79f0af498fbab0e424669497170669bd9e93b81a62babc01) <|
  .guard (.op2 .eq (.obs 125) (.load .init (.lit 0x8d25ea8ee309999a79f0af498fbab0e424669497170669bd9e93b81a62babc01))) true <|
  .charge 52 <|
  .guard (.op2 .and (.lit 255) (.obs 125)) false <|
  .charge 30 <|
  .guard (.op2 .eq (.obs 151) (.op2 .sub (.op2 .shl (.lit 160) (.lit 1)) (.lit 1))) true <|
  .charge 69 <|
  .eff .gas [] [173] <|
  .call .staticcall [(.obs 173), (.op2 .and (.obs 151) (.lit 0xe10b6f6b275de231345c20d14ab812db62151b00)), (.lit 128), (.lit 4), (.lit 128), (.lit 32)] (.lit 160) (.part (.op2 .shl (.lit 224) (.lit 0x5c975abb)) 0 4 .nil) 174 32 <|
  .charge 9 <|
  .guard (.op2 .eq (.obs 177) (.op1 .iszero (.op1 .iszero (.obs 174)))) true <|
  .charge 3 <|
  .guard (.obs 177) true <|
  .charge 25 <|
  .eff .returndatasize [] [187] <|
  .charge 18 <|
  .guard (.op2 .eq (.obs 193) (.op2 .and (.op2 .add (.obs 187) (.lit 31)) (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0))) true <|
  .charge 61 <|
  .guard (.op2 .eq (.obs 213) (.op2 .sub (.op2 .add (.lit 128) (.obs 187)) (.lit 128))) true <|
  .charge 6 <|
  .guard (.op2 .eq (.obs 215) (.op1 .iszero (.op2 .slt (.obs 213) (.lit 32)))) true <|
  .charge 3 <|
  .guard (.obs 215) true <|
  .charge 17 <|
  .guard (.op2 .eq (.obs 220) (.word (.rd 174 0 32 .nil))) true <|
  .charge 9 <|
  .guard (.op2 .eq (.obs 223) (.op1 .iszero (.op1 .iszero (.obs 220)))) true <|
  .charge 9 <|
  .guard (.op2 .eq (.obs 220) (.obs 223)) true <|
  .charge 57 <|
  .guard (.op1 .iszero (.obs 220)) true <|
  .charge 29 <|
  .guard (.op2 .eq (.op2 .add (.lit 128) (.obs 193)) (.lit 160)) true <|
  .charge 21 <|
  .guard (.op2 .eq (.obs 257) (.op2 .sub (.op2 .shl (.lit 160) (.lit 1)) (.lit 1))) true <|
  .charge 18 <|
  .guard (.op2 .eq (.obs 263) (.op2 .add (.op2 .add (.lit 128) (.obs 193)) (.lit 4))) true <|
  .guard (.op2 .eq (.obs 263) (.lit 164)) true <|
  .charge 39 <|
  .guard (.op2 .eq (.obs 275) (.op2 .add (.lit 36) (.op2 .add (.lit 128) (.obs 193)))) true <|
  .charge 18 <|
  .guard (.op2 .eq (.obs 281) (.op2 .sub (.obs 275) (.op2 .add (.lit 128) (.obs 193)))) true <|
  .charge 6 <|
  .eff .gas [] [284] <|
  .guard (.op2 .eq (.op2 .add (.lit 128) (.obs 193)) (.lit 160)) true <|
  .guard (.op2 .eq (.obs 281) (.lit 36)) true <|
  .guard (.op2 .eq (.op2 .add (.lit 128) (.obs 193)) (.lit 160)) true <|
  .call .staticcall [(.obs 284), (.op2 .and (.obs 257) (.lit 0xe10b6f6b275de231345c20d14ab812db62151b00)), (.lit 160), (.lit 36), (.lit 160), (.lit 32)] (.lit 224) (.part (.op2 .shl (.lit 224) (.lit 0xfbac3951)) 0 4 (.cons (.op2 .and (.arg (.lit 0) 4) (.obs 257)) .nil)) 285 32 <|
  .charge 9 <|
  .guard (.op2 .eq (.obs 288) (.op1 .iszero (.op1 .iszero (.obs 285)))) true <|
  .charge 3 <|
  .guard (.obs 288) true <|
  .charge 25 <|
  .eff .returndatasize [] [298] <|
  .charge 18 <|
  .guard (.op2 .eq (.obs 304) (.op2 .and (.op2 .add (.obs 298) (.lit 31)) (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0))) true <|
  .charge 6 <|
  .guard (.op2 .eq (.obs 306) (.op2 .add (.op2 .add (.lit 128) (.obs 193)) (.obs 304))) true <|
  .charge 17 <|
  .guard (.op2 .eq (.obs 312) (.op2 .add (.op2 .add (.lit 128) (.obs 193)) (.obs 298))) true <|
  .charge 38 <|
  .guard (.op2 .eq (.obs 324) (.op2 .sub (.obs 312) (.op2 .add (.lit 128) (.obs 193)))) true <|
  .charge 6 <|
  .guard (.op2 .eq (.obs 326) (.op1 .iszero (.op2 .slt (.obs 324) (.lit 32)))) true <|
  .charge 3 <|
  .guard (.obs 326) true <|
  .charge 14 <|
  .guard (.op2 .eq (.op2 .add (.lit 128) (.obs 193)) (.lit 160)) true <|
  .charge 3 <|
  .guard (.op2 .eq (.obs 331) (.word (.rd 285 0 32 .nil))) true <|
  .charge 9 <|
  .guard (.op2 .eq (.obs 334) (.op1 .iszero (.op1 .iszero (.obs 331)))) true <|
  .charge 9 <|
  .guard (.op2 .eq (.obs 331) (.obs 334)) true <|
  .charge 38 <|
  .guard (.op1 .iszero (.obs 331)) true <|
  .charge 31 <|
  .guard (.op2 .eq (.obs 306) (.lit 192)) true <|
  .charge 18 <|
  .guard (.op2 .eq (.obs 363) (.op2 .sub (.op2 .shl (.lit 160) (.lit 1)) (.lit 1))) true <|
  .charge 18 <|
  .guard (.op2 .eq (.op2 .add (.obs 306) (.lit 4)) (.lit 196)) true <|
  .charge 45 <|
  .guard (.op2 .eq (.obs 383) (.op2 .sub (.op2 .add (.lit 36) (.obs 306)) (.obs 306))) true <|
  .charge 6 <|
  .eff .gas [] [386] <|
  .guard (.op2 .eq (.obs 306) (.lit 192)) true <|
  .guard (.op2 .eq (.obs 383) (.lit 36)) true <|
  .guard (.op2 .eq (.obs 306) (.lit 192)) true <|
  .call .staticcall [(.obs 386), (.op2 .and (.lit 0xe10b6f6b275de231345c20d14ab812db62151b00) (.obs 363)), (.lit 192), (.lit 36), (.lit 192), (.lit 32)] (.lit 256) (.part (.op2 .shl (.lit 224) (.lit 0xfbac3951)) 0 4 (.cons (.op2 .and (.obs 363) (.env .caller)) .nil)) 387 32 <|
  .charge 9 <|
  .guard (.op2 .eq (.obs 390) (.op1 .iszero (.op1 .iszero (.obs 387)))) true <|
  .charge 3 <|
  .guard (.obs 390) true <|
  .charge 25 <|
  .eff .returndatasize [] [400] <|
  .charge 18 <|
  .guard (.op2 .eq (.obs 406) (.op2 .and (.op2 .add (.obs 400) (.lit 31)) (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0))) true <|
  .charge 61 <|
  .guard (.op2 .eq (.obs 426) (.op2 .sub (.op2 .add (.obs 306) (.obs 400)) (.obs 306))) true <|
  .charge 6 <|
  .guard (.op2 .eq (.obs 428) (.op1 .iszero (.op2 .slt (.obs 426) (.lit 32)))) true <|
  .charge 3 <|
  .guard (.obs 428) true <|
  .charge 14 <|
  .guard (.op2 .eq (.obs 306) (.lit 192)) true <|
  .charge 3 <|
  .guard (.op2 .eq (.obs 433) (.word (.rd 387 0 32 .nil))) true <|
  .charge 9 <|
  .guard (.op2 .eq (.obs 436) (.op1 .iszero (.op1 .iszero (.obs 433)))) true <|
  .charge 9 <|
  .guard (.op2 .eq (.obs 433) (.obs 436)) true <|
  .charge 38 <|
  .guard (.op1 .iszero (.obs 433)) true <|
  .charge 75 <|
  .guard (.op2 .eq (.obs 472) (.op2 .sub (.op2 .shl (.lit 160) (.lit 1)) (.lit 1))) true <|
  .charge 9 <|
  .guard (.op2 .and (.env .caller) (.obs 472)) true <|
  .charge 26 <|
  .guard (.op2 .eq (.obs 482) (.op2 .sub (.op2 .shl (.lit 160) (.lit 1)) (.lit 1))) true <|
  .charge 9 <|
  .guard (.op2 .and (.arg (.lit 0) 4) (.obs 482)) true <|
  .charge 106 <|
  .guard (.op2 .eq (.obs 517) (.op2 .sub (.op2 .shl (.lit 160) (.lit 1)) (.lit 1))) true <|
  .charge 9 <|
  .guard (.op2 .and (.env .caller) (.obs 517)) true <|
  .charge 26 <|
  .guard (.op2 .eq (.obs 527) (.op2 .sub (.op2 .shl (.lit 160) (.lit 1)) (.lit 1))) true <|
  .charge 77 <|
  .guard (.op2 .eq (.obs 540) (.keccak (.cons (.op2 .and (.env .caller) (.obs 527)) (.cons (.lit 0x52c63247e1f47db19d5ce0460030c497f067ca4cebf71ba98eeadabe20bace00) .nil)))) true <|
  .eff .sload [(.obs 540)] [541] <|
  .charge 12 <|
  .guard (.op2 .eq (.obs 545) (.op1 .iszero (.op2 .lt (.obs 541) (.arg (.lit 0) 36)))) true <|
  .charge 3 <|
  .guard (.obs 545) true <|
  .charge 26 <|
  .guard (.op2 .eq (.obs 553) (.op2 .sub (.op2 .shl (.lit 160) (.lit 1)) (.lit 1))) true <|
  .charge 77 <|
  .guard (.op2 .eq (.obs 566) (.keccak (.cons (.op2 .and (.env .caller) (.obs 553)) (.cons (.lit 0x52c63247e1f47db19d5ce0460030c497f067ca4cebf71ba98eeadabe20bace00) .nil)))) true <|
  .charge 15 <|
  .sstore (.obs 566) (.op2 .sub (.obs 541) (.arg (.lit 0) 36)) <|
  .charge 16 <|
  .guard (.op2 .eq (.obs 578) (.op2 .sub (.op2 .shl (.lit 160) (.lit 1)) (.lit 1))) true <|
  .charge 9 <|
  .guard (.op2 .and (.arg (.lit 0) 4) (.obs 578)) true <|
  .charge 26 <|
  .guard (.op2 .eq (.obs 588) (.op2 .sub (.op2 .shl (.lit 160) (.lit 1)) (.lit 1))) true <|
  .charge 77 <|
  .guard (.op2 .eq (.obs 601) (.keccak (.cons (.op2 .and (.arg (.lit 0) 4) (.obs 588)) (.cons (.lit 0x52c63247e1f47db19d5ce0460030c497f067ca4cebf71ba98eeadabe20bace00) .nil)))) true <|
  .charge 3 <|
  .eff .sload [(.obs 601)] [603] <|
  .charge 9 <|
  .sstore (.obs 601) (.op2 .add (.arg (.lit 0) 36) (.obs 603)) <|
  .charge 19 <|
  .guard (.op2 .eq (.obs 614) (.op2 .sub (.op2 .shl (.lit 160) (.lit 1)) (.lit 1))) true <|
  .charge 21 <|
  .guard (.op2 .eq (.obs 621) (.op2 .sub (.op2 .shl (.lit 160) (.lit 1)) (.lit 1))) true <|
  .charge 24 <|
  .guard (.op2 .eq (.op2 .add (.obs 306) (.obs 406)) (.lit 224)) true <|
  .charge 9 <|
  .guard (.op2 .eq (.obs 632) (.op2 .add (.lit 32) (.op2 .add (.obs 306) (.obs 406)))) true <|
  .charge 27 <|
  .guard (.op2 .eq (.obs 640) (.op2 .sub (.obs 632) (.op2 .add (.obs 306) (.obs 406)))) true <|
  .charge 3 <|
  .guard (.op2 .eq (.op2 .add (.obs 306) (.obs 406)) (.lit 224)) true <|
  .guard (.op2 .eq (.obs 640) (.lit 32)) true <|
  .charge 1756 <|
  .log [(.lit 0xddf252ad1be2c89b69c2b068fc378daa952ba7f163c4a11628f55a4df523b3ef), (.op2 .and (.obs 621) (.env .caller)), (.op2 .and (.obs 614) (.arg (.lit 0) 4))] (.cons (.arg (.lit 0) 36) .nil) <|
  .charge 35 <|
  .guard (.op2 .eq (.obs 654) (.op2 .sub (.op2 .shl (.lit 160) (.lit 1)) (.lit 1))) true <|
  .charge 21 <|
  .guard (.op2 .eq (.obs 661) (.op2 .sub (.op2 .shl (.lit 160) (.lit 1)) (.lit 1))) true <|
  .charge 33 <|
  .eff .sload [(.lit 0x395525728d1d6f4af44d273368682dd92b28e7464d750ef3212d3cb7f5959d02)] [672] <|
  .charge 51 <|
  .guard (.op2 .eq (.obs 690) (.op1 .iszero (.op2 .lt (.env .timestamp) (.obs 672)))) true <|
  .charge 6 <|
  .guard (.op2 .lt (.env .timestamp) (.obs 672)) false <|
  .charge 21 <|
  .eff .sload [(.lit 0x395525728d1d6f4af44d273368682dd92b28e7464d750ef3212d3cb7f5959d01)] [698] <|
  .charge 6 <|
  .guard (.op2 .eq (.obs 700) (.op1 .iszero (.op1 .iszero (.obs 698)))) true <|
  .charge 7 <|
  .guard (.op1 .iszero (.obs 700)) true <|
  .charge 14 <|
  .eff .sload [(.lit 0x395525728d1d6f4af44d273368682dd92b28e7464d750ef3212d3cb7f5959d00)] [707] <|
  .charge 14 <|
  .guard (.op2 .sub (.lit 0) (.obs 707)) false <|
  .charge 123 <|
  .guard (.op2 .eq (.obs 748) (.op2 .lt (.op3 .mulmod (.arg (.lit 0) 36) (.lit 0xde0b6b3a7640000) (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)) (.op2 .mul (.lit 0xde0b6b3a7640000) (.arg (.lit 0) 36)))) true <|
  .charge 12 <|
  .guard (.op2 .eq (.obs 752) (.op2 .sub (.op3 .mulmod (.arg (.lit 0) 36) (.lit 0xde0b6b3a7640000) (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)) (.op2 .mul (.lit 0xde0b6b3a7640000) (.arg (.lit 0) 36)))) true <|
  .charge 49 <|
  .guard (.op2 .eq (.obs 769) (.op2 .sub (.lit 0) (.op2 .sub (.obs 752) (.obs 748)))) true <|
  .charge 3 <|
  .guard (.obs 769) false <|
  .charge 38 <|
  .guard (.op2 .eq (.obs 778) (.op2 .div (.op2 .mul (.lit 0xde0b6b3a7640000) (.arg (.lit 0) 36)) (.lit 0xde0b6b3a7640000))) true <|
  .charge 57 <|
  .guard (.op2 .eq (.op2 .add (.obs 306) (.obs 406)) (.lit 224)) true <|
  .charge 12 <|
  .guard (.op2 .eq (.obs 801) (.op2 .add (.op2 .add (.obs 306) (.obs 406)) (.lit 32))) true <|
  .charge 9 <|
  .guard (.op2 .eq (.obs 801) (.lit 256)) true <|
  .charge 9 <|
  .guard (.op2 .eq (.obs 806) (.op2 .add (.lit 64) (.op2 .add (.obs 306) (.obs 406)))) true <|
  .charge 15 <|
  .guard (.op2 .eq (.obs 811) (.op2 .sub (.obs 806) (.op2 .add (.obs 306) (.obs 406)))) true <|
  .charge 3 <|
  .guard (.op2 .eq (.op2 .add (.obs 306) (.obs 406)) (.lit 224)) true <|
  .guard (.op2 .eq (.obs 811) (.lit 64)) true <|
  .charge 2012 <|
  .log [(.lit 0x37e7f0db430edc9dd31bc66f25f8449353aa0818f503b906747dd8f286cd3802), (.op2 .and (.obs 661) (.env .caller)), (.op2 .and (.obs 654) (.arg (.lit 0) 4))] (.cons (.arg (.lit 0) 36) (.cons (.obs 778) .nil)) <|
  .charge 99 <|
  .guard (.op2 .eq (.op2 .add (.obs 306) (.obs 406)) (.lit 224)) true <|
  .charge 9 <|
  .guard (.op2 .eq (.obs 850) (.op2 .add (.lit 32) (.op2 .add (.obs 306) (.obs 406)))) true <|
  .charge 16 <|
  .guard (.op2 .eq (.obs 856) (.op2 .sub (.obs 850) (.op2 .add (.obs 306) (.obs 406)))) true <|
  .charge 3 <|
  .guard (.op2 .eq (.op2 .add (.obs 306) (.obs 406)) (.lit 224)) true <|
  .guard (.op2 .eq (.obs 856) (.lit 32)) true <|
  .ret (.cons (.lit 1) .nil) 32

set_option maxRecDepth 100000 in
theorem equityImpl_traced : ((trace equityImplCfg equityImplTable.getOp equityImplTable.jumpOk equityImplSteps 900 .entry).toOption.map (Tree.pack 0)) =
    some equityImplPath := by
  decide +kernel

theorem equityImpl_ordered : equityImplPath.ordered 0 = true := by decide +kernel

#assert_std_axioms equityImpl_traced

end Dreggference.Evm.TokenPath
