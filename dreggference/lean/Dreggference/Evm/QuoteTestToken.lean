-- SPDX-License-Identifier: Apache-2.0 OR MIT
import Dreggference.Evm.CompileSound
import Dsig.Tactics.StdAxioms

/-!
Local Osaka RFQ fixture. A single mint of 300 units, with balances and
allowances measured by the same token calls the vault makes for ERC-20.
This test asset has no administrative owner and no use outside the fixture.
-/
namespace Dreggference.Evm.QuoteTestToken
set_option autoImplicit false
open Dreggference.Evm EvmDsl

private def c := pushNat
private def cd (i : Nat) := eCalldataLoad (c i)
private def need (x : EvmStmt) := require x "InvalidTokenCall()"
private def addr (x : EvmStmt) := need (eAnd (eNe x (c 0)) (eIsZero (eShr x (c 160))))
private def balance (x : EvmStmt) := eSloadMap x 1
private def allowance (a b : EvmStmt) := eMapSlot2 a b 2
private def move (a b n : EvmStmt) := seqList [
  addr a,addr b,need (eGe (balance a) n),
  sstoreMap a 1 (eSub (balance a) n),
  sstoreMap b 1 (eAdd (balance b) n),
  emitEvent "Transfer(address,address,uint256)" [a,b] [n],returnWords [c 1]]

def prog : EvmProg := {
  fns := #[]
  main := seqList [
    need (eEq eChainId (c 31337)), need (eIsZero eCallvalue),
    selectorDispatch [
      ("mint(address,uint256)",seqList [
        addr (cd 4),need (eIsZero (eSload (c 0))),need (eEq (cd 36) (c 300)),
        sstore (c 0) (c 300),sstoreMap (cd 4) 1 (c 300),
        emitEvent "Transfer(address,address,uint256)" [c 0,cd 4] [c 300],stopOk]),
      ("balanceOf(address)", returnWords [balance (cd 4)]),
      ("approve(address,uint256)",seqList [
        addr (cd 4),sstore (allowance eCaller (cd 4)) (cd 36),
        emitEvent "Approval(address,address,uint256)" [eCaller,cd 4] [cd 36],returnWords [c 1]]),
      ("allowance(address,address)",returnWords [eSload (allowance (cd 4) (cd 36))]),
      ("transferFrom(address,address,uint256)",seqList [
        setVar 1 (allowance (cd 4) eCaller),setVar 2 (eSload (getVar 1)),
        need (eGe (getVar 2) (cd 68)),sstore (getVar 1) (eSub (getVar 2) (cd 68)),
        move (cd 4) (cd 36) (cd 68)]),
      ("transfer(address,uint256)",move eCaller (cd 4) (cd 36))]
      (revertErr "InvalidTokenCall()")] }

theorem prog_refines (code : ByteArray) (hc : prog.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (prog.eval ctx s) :=
  evmCompile_sound_jaune_exit _ code hc ctx hCode s hEmpty

#assert_std_axioms prog_refines
end Dreggference.Evm.QuoteTestToken
