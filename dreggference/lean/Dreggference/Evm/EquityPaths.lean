-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.SymPack
import Dreggference.Evm.TokenCode

/-!
# Paths of the stock tokens on Robinhood Chain: the proxy and its beacon

`…Path` is the one path of each entry point that returns: charges added up, reads, writes, calls and the
conditions it took. `…_traced`: tracing the deployed bytes gives exactly it, by the kernel's evaluation.
-/

namespace Dreggference.Evm.TokenPath
open Jaune Dreggference.Evm.Sym Dreggference.Evm.TokenCode
set_option autoImplicit false

/-- The words the trace of this path reads: where a branch goes, and what is copied or stored where. -/
def beaconImplementationSteps : Steps := hintSteps
  [(7, 1, 1)] 0

def beaconImplementationCfg : Cfg := { features := features, selector := some 0x5c60da1b, cdsize := some 4, code := some equityBeaconTable }

def beaconImplementationPath : Tree :=
  .charge 29 <|
  .guard (.op1 .iszero (.env .callvalue)) true <|
  .charge 182 <|
  .sload (.lit 1) <|
  .guard (.op2 .eq (.obs 52) (.load .init (.lit 1))) true <|
  .charge 21 <|
  .guard (.op2 .eq (.obs 59) (.op2 .sub (.op2 .shl (.lit 160) (.lit 1)) (.lit 1))) true <|
  .charge 36 <|
  .guard (.op2 .eq (.obs 70) (.op2 .sub (.op2 .shl (.lit 160) (.lit 1)) (.lit 1))) true <|
  .charge 9 <|
  .guard (.op2 .eq (.obs 73) (.op2 .and (.op2 .and (.obs 59) (.obs 52)) (.obs 70))) true <|
  .charge 48 <|
  .ret (.cons (.obs 73) .nil) 32

set_option maxRecDepth 100000 in
theorem beaconImplementation_traced : ((trace beaconImplementationCfg equityBeaconTable.getOp equityBeaconTable.jumpOk beaconImplementationSteps 900 .entry).toOption.map (Tree.pack 0)) =
    some beaconImplementationPath := by
  decide +kernel

theorem beaconImplementation_ordered : beaconImplementationPath.ordered 0 = true := by decide +kernel

#assert_std_axioms beaconImplementation_traced

/-- The words the trace of this path reads: where a branch goes, and what is copied or stored where. -/
def beaconPausedSteps : Steps := hintSteps
  [(7, 1, 1)] 0

def beaconPausedCfg : Cfg := { features := features, selector := some 0x5c975abb, cdsize := some 4, code := some equityBeaconTable }

def beaconPausedPath : Tree :=
  .charge 29 <|
  .guard (.op1 .iszero (.env .callvalue)) true <|
  .charge 116 <|
  .sload (.lit 1) <|
  .guard (.op2 .eq (.obs 37) (.load .init (.lit 1))) true <|
  .charge 23 <|
  .guard (.op2 .eq (.obs 44) (.op2 .div (.obs 37) (.op2 .shl (.lit 160) (.lit 1)))) true <|
  .charge 30 <|
  .guard (.op2 .eq (.obs 53) (.op1 .iszero (.op2 .and (.lit 255) (.obs 44)))) true <|
  .charge 40 <|
  .ret (.cons (.op1 .iszero (.obs 53)) .nil) 32

set_option maxRecDepth 100000 in
theorem beaconPaused_traced : ((trace beaconPausedCfg equityBeaconTable.getOp equityBeaconTable.jumpOk beaconPausedSteps 900 .entry).toOption.map (Tree.pack 0)) =
    some beaconPausedPath := by
  decide +kernel

theorem beaconPaused_ordered : beaconPausedPath.ordered 0 = true := by decide +kernel

#assert_std_axioms beaconPaused_traced

/-- The words the trace of this path reads: where a branch goes, and what is copied or stored where. -/
def beaconBlockedSteps : Steps := hintSteps
  [(7, 1, 1), (65, 1, 1), (84, 1, 1)] 0

def beaconBlockedCfg : Cfg := { features := features, selector := some 0xfbac3951, cdsize := some 36, code := some equityBeaconTable }

def beaconBlockedPath : Tree :=
  .charge 29 <|
  .guard (.op1 .iszero (.env .callvalue)) true <|
  .charge 221 <|
  .guard (.op2 .eq (.obs 63) (.op1 .iszero (.op2 .slt (.lit 32) (.lit 32)))) true <|
  .charge 3 <|
  .guard (.obs 63) true <|
  .charge 50 <|
  .guard (.op2 .eq (.obs 78) (.op2 .sub (.op2 .shl (.lit 160) (.lit 1)) (.lit 1))) true <|
  .charge 12 <|
  .guard (.op2 .eq (.obs 82) (.op2 .eq (.arg (.lit 0) 4) (.op2 .and (.arg (.lit 0) 4) (.obs 78)))) true <|
  .charge 3 <|
  .guard (.obs 82) true <|
  .charge 117 <|
  .guard (.op2 .eq (.obs 107) (.keccak (.cons (.arg (.lit 0) 4) (.cons (.lit 2) .nil)))) true <|
  .sload (.obs 107) <|
  .guard (.op2 .eq (.obs 108) (.load .init (.obs 107))) true <|
  .charge 30 <|
  .guard (.op2 .eq (.obs 117) (.op1 .iszero (.op2 .and (.lit 255) (.obs 108)))) true <|
  .charge 40 <|
  .ret (.cons (.op1 .iszero (.obs 117)) .nil) 32

set_option maxRecDepth 100000 in
theorem beaconBlocked_traced : ((trace beaconBlockedCfg equityBeaconTable.getOp equityBeaconTable.jumpOk beaconBlockedSteps 900 .entry).toOption.map (Tree.pack 0)) =
    some beaconBlockedPath := by
  decide +kernel

theorem beaconBlocked_ordered : beaconBlockedPath.ordered 0 = true := by decide +kernel

#assert_std_axioms beaconBlocked_traced

/-- The words the trace of this path reads: where a branch goes, and what is copied or stored where. -/
def equityProxySteps : Steps := hintSteps
  [(46, 1, 1), (84, 1, 1), (98, 1, 1), (129, 2, 32), (137, 1, 32)] 32

def equityProxyCfg : Cfg := { features := features, selector := some 0xa9059cbb, cdsize := some 68, code := some equityProxyTable }

def equityProxyPath : Tree :=
  .charge 71 <|
  .guard (.op2 .eq (.obs 18) (.op2 .sub (.op2 .shl (.lit 160) (.lit 1)) (.lit 1))) true <|
  .charge 69 <|
  .eff .gas [] [40] <|
  .call .staticcall [(.obs 40), (.op2 .and (.obs 18) (.lit 0xe10b6f6b275de231345c20d14ab812db62151b00)), (.lit 128), (.lit 4), (.lit 128), (.lit 32)] (.lit 160) (.part (.op2 .shl (.lit 224) (.lit 0x5c60da1b)) 0 4 .nil) 41 32 <|
  .charge 9 <|
  .guard (.op2 .eq (.obs 44) (.op1 .iszero (.op1 .iszero (.obs 41)))) true <|
  .charge 3 <|
  .guard (.obs 44) true <|
  .charge 25 <|
  .eff .returndatasize [] [54] <|
  .charge 18 <|
  .guard (.op2 .eq (.obs 60) (.op2 .and (.op2 .add (.obs 54) (.lit 31)) (.lit 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe0))) true <|
  .charge 61 <|
  .guard (.op2 .eq (.obs 80) (.op2 .sub (.op2 .add (.lit 128) (.obs 54)) (.lit 128))) true <|
  .charge 6 <|
  .guard (.op2 .eq (.obs 82) (.op1 .iszero (.op2 .slt (.obs 80) (.lit 32)))) true <|
  .charge 3 <|
  .guard (.obs 82) true <|
  .charge 17 <|
  .guard (.op2 .eq (.obs 87) (.word (.rd 41 0 32 .nil))) true <|
  .charge 15 <|
  .guard (.op2 .eq (.obs 92) (.op2 .sub (.op2 .shl (.lit 160) (.lit 1)) (.lit 1))) true <|
  .charge 12 <|
  .guard (.op2 .eq (.obs 96) (.op2 .eq (.obs 87) (.op2 .and (.obs 87) (.obs 92)))) true <|
  .charge 3 <|
  .guard (.obs 96) true <|
  .charge 90 <|
  .eff .gas [] [124] <|
  .call .delegatecall [(.obs 124), (.obs 87), (.lit 0), (.lit 68), (.lit 0), (.lit 0)] (.lit 160) (.cd (.lit 0) 0 68 .nil) 125 0 <|
  .eff .returndatasize [] [126] <|
  .charge 4 <|
  .guard (.op2 .eq (.obs 126) (.lit 32)) true <|
  .branch (.op2 .lt (.rdsize 125) (.lit 32)) (.invalid) <|
  .charge 18 <|
  .guard (.op1 .iszero (.obs 125)) false <|
  .charge 10 <|
  .eff .returndatasize [] [135] <|
  .charge 2 <|
  .guard (.op2 .eq (.obs 135) (.lit 32)) true <|
  .ret (.rd 125 0 32 .nil) 32

set_option maxRecDepth 100000 in
theorem equityProxy_traced : ((trace equityProxyCfg equityProxyTable.getOp equityProxyTable.jumpOk equityProxySteps 900 .entry).toOption.map (Tree.pack 0)) =
    some equityProxyPath := by
  decide +kernel

theorem equityProxy_ordered : equityProxyPath.ordered 0 = true := by decide +kernel

#assert_std_axioms equityProxy_traced

end Dreggference.Evm.TokenPath
