-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CompileSound
import Dreggference.Evm.Tactics
import Dreggference.Evm.DreggFiVaultCrossChain
import Dreggference.Evm.DreggFiYieldAdapter
import Dsig.Tactics.StdAxioms

/-!
# `DreggFiDepositFactory`: counterfactual `CREATE2` deposit addresses for `DreggFiVault`

A deposit address is fixed before anything is deployed there. Its parameters

  `P = (vault, ownerRoot, appTag, salt24, relayerFeeCap, rescuer)`

are bound into the `CREATE2` salt

  `salt = keccak256("DRGDEPFACTORY/v1" || vault || ownerRoot || appTag || salt24 || relayerFeeCap_be16 || rescuer)`

and the address is `keccak256(0xff || factory || salt || sweeperInitCodeHash)[12:]`, where
`sweeperInitCodeHash` is the hash of the sweeper's (`dreggFiDepositSweeperProg`) creation code. Anyone can send ETH or an ERC-20 to the address (an exchange withdrawal, a plain wallet
transfer) while nothing is deployed there.

* `sweepEth(P, relayerFee)` / `sweepErc20(token, P, relayerFee)`: permissionless. Deploys the
  sweeper on first use, has it hand its whole balance of the asset to the factory, measures what
  the factory actually received, pays `relayerFee` to the caller and deposits the rest into
  `vault.depositEth` / `vault.depositErc20` as the note `(asset, amount - relayerFee, ownerRoot,
  appTag, salt24)`. `relayerFee > relayerFeeCap` reverts before anything happens, and so does a
  sweep that would deposit nothing. The deposit is idle vault liability: no yield market's supply
  cap can refuse it.
* `rescueEth(to, P)` / `rescueErc20(token, to, P)`: only the bound `rescuer` may move the
  address's balance to `to` (tokens the vault cannot hold, dust).

The sweeper stays deployed. Its creation code records the deploying factory in slot `0`; its
runtime stops at once on empty calldata or any other caller (so later plain transfers to the
address still succeed) and, for the factory, moves its whole balance of one asset to one recipient
and returns the amount. Its creation code is a constant, so `sweeperInitCodeHash` is computed here
and the deposit address needs one `keccak256` of `85` bytes. The factory holds no storage; two transient slots carry the
reentrancy mode and the one sweeper whose ETH the fallback accepts mid-sweep.
-/

namespace Dreggference.Evm

set_option autoImplicit false

open EvmDsl Elab Tactics

/-! ## 1. The sweeper -/

/-- Empty revert. -/
def sRevert : EvmStmt := seqList [pushNat 0, pushNat 0, .halt .revertOp]

/-- Sweeper runtime. Slot `0` holds the factory (written by the creation code). Calldata from the
factory is `(bytes32 token, bytes32 to)`, `token = 0` for ETH; the sweeper moves its whole balance of
that asset to `to` and returns the amount. Empty calldata (a plain transfer) and any other caller
stop at once, so the address keeps accepting deposits after the first sweep. -/
def sweeperMain : EvmStmt :=
  ifThenElse (eOr (eIsZero eCalldataSize) (eNe eCaller (eSload (pushNat 0))))
    stopOk
    (seqList [
      ifThenElse (eIsZero (eCalldataLoad (pushNat 0)))
        (seqList [
          mstore (pushNat 0) eSelfBalance,
          unlessDo
            (eCall eGas (eCalldataLoad (pushNat 32)) (eMload (pushNat 0))
              (pushNat 0) (pushNat 0) (pushNat 0) (pushNat 0))
            sRevert
        ])
        (seqList [
          mstore (pushNat 0) (pushWord (abiSelectorLeftWord "balanceOf(address)")),
          mstore (pushNat 4) eAddress,
          -- `binOp` evaluates its right operand first: the call's flag goes to `0xa0` before
          -- `RETURNDATASIZE` is read.
          mstore (pushNat 0xa0)
            (eStaticCall eGas (eCalldataLoad (pushNat 0)) (pushNat 0) (pushNat 36) (pushNat 0) (pushNat 32)),
          unlessDo (eAnd (eMload (pushNat 0xa0)) (eGe eReturndataSize (pushNat 32))) sRevert,
          -- `mem[0..32]` = balance; `transfer(to, balance)` is assembled at `0x20..0x64`.
          whenDo (eMload (pushNat 0)) (seqList [
            mstore (pushNat 0x20) (pushWord (abiSelectorLeftWord "transfer(address,uint256)")),
            mstore (pushNat 0x24) (eCalldataLoad (pushNat 32)),
            mstore (pushNat 0x44) (eMload (pushNat 0)),
            mstore (pushNat 0x80) (pushNat 0),
            mstore (pushNat 0xa0)
              (eCall eGas (eCalldataLoad (pushNat 0)) (pushNat 0) (pushNat 0x20) (pushNat 68) (pushNat 0x80) (pushNat 32)),
            unlessDo
              (eAnd (eMload (pushNat 0xa0))
                (eOr (eIsZero eReturndataSize)
                  (eAnd (eGe eReturndataSize (pushNat 32)) (eEq (eMload (pushNat 0x80)) (pushNat 1)))))
              sRevert
          ])
        ]),
      pushNat 32, pushNat 0, .halt .returnOp
    ])

def dreggFiDepositSweeperProg : EvmProg := { fns := #[], main := sweeperMain }

/-- Sweeper runtime bytes (empty if it did not compile; the `#guard` below rules that out). -/
def sweeperRuntime : ByteArray :=
  match dreggFiDepositSweeperProg.compile with
  | .ok c => c
  | .error _ => ByteArray.empty

/-- Sweeper creation code: `CALLER PUSH0 SSTORE` (slot `0` := the deploying factory), then the
`wrapCreationBytecode` copy-and-return of the runtime, its header `14` bytes long. -/
def sweeperInitCode : List UInt8 :=
  [0x33, 0x5f, 0x55] ++ encodePush2 sweeperRuntime.size ++ [0x80] ++ encodePush2 14 ++
    [0x5f, 0x39, 0x5f, 0xf3] ++ sweeperRuntime.data.toList

/-- `keccak256(sweeperInitCode)`, the `CREATE2` init-code hash of every deposit address. -/
def sweeperInitCodeHash : Word := keccak256Word sweeperInitCode

#guard dreggFiDepositSweeperProg.compile.isOk
#guard (sweeperInitCode.drop 14) == sweeperRuntime.data.toList

/-! ## 2. Factory memory map, transient slots, salt and address -/

/-- Creation code is assembled at `0x4000`, clear of the `0x1000` call buffer and `0x3000` return
buffer. -/
def fInitBase : Nat := 0x4000
/-- `0xff || factory || salt || initHash` is assembled at `0x0d0b..0x0d60`. -/
def fAddrBuf : Nat := 0x0d00

def fTSlotMode : Nat := 1
/-- The sweeper whose ETH the fallback accepts during a sweep. -/
def fTSlotExpected : Nat := 2

/-- The creation code as 32-byte words. -/
def sweeperInitWords : List Word :=
  (List.range ((sweeperInitCode.length + 31) / 32)).map fun k =>
    let chunk := (sweeperInitCode.drop (32 * k)).take 32
    bytesToWordBE (chunk ++ List.replicate (32 - chunk.length) 0)

/-- Write the creation code to `fInitBase`. -/
def fWriteInitCode : EvmStmt :=
  seqList (sweeperInitWords.zipIdx.map fun (w, k) => mstore (pushNat (fInitBase + 32 * k)) (pushWord w))

/-- `fn[0] = _saltAt`: `var 32` = calldata offset of `P` -> `var 47 = salt`. Rejects dirty ABI
padding and `vault = 0`. -/
def fFnSaltAt : EvmFn := {
  name := "_saltAt"
  body := seqList [
    decodeAbiUintToVar 160 (getVar 32) 36,
    require (eNe (getVar 36) (pushNat 0)) "InvalidTerms()",
    decodeAbiFixedBytesToVar 24 (eAdd (getVar 32) (pushNat 96)) 36,
    decodeAbiUintToVar 128 (eAdd (getVar 32) (pushNat 128)) 36,
    decodeAbiUintToVar 160 (eAdd (getVar 32) (pushNat 160)) 36,
    setVar 47 (eKeccakPacked [
      .ascii "DRGDEPFACTORY/v1",
      .addr (eCalldataLoad (getVar 32)),
      .b32  (eCalldataLoad (eAdd (getVar 32) (pushNat 32))),
      .b32  (eCalldataLoad (eAdd (getVar 32) (pushNat 64))),
      .b24  (eCalldataLoad (eAdd (getVar 32) (pushNat 96))),
      .u128 (eCalldataLoad (eAdd (getVar 32) (pushNat 128))),
      .addr (eCalldataLoad (eAdd (getVar 32) (pushNat 160)))
    ])
  ]
}

/-- `fn[1] = _sweeperOf`: `var 32 = salt` -> `var 47` = the deposit address. -/
def fFnSweeperOf : EvmFn := {
  name := "_sweeperOf"
  body := seqList [
    mstore (pushNat fAddrBuf) eAddress,
    mstore8 (pushNat (fAddrBuf + 11)) (pushNat 0xff),
    mstore (pushNat (fAddrBuf + 32)) (getVar 32),
    mstore (pushNat (fAddrBuf + 64)) (pushWord sweeperInitCodeHash),
    setVar 47 (eAnd (eKeccakMem (pushNat (fAddrBuf + 11)) (pushNat 85)) (pushNat ((1 <<< 160) - 1)))
  ]
}

/-- `fn[2] = _ensureDeployed`: `var 32 = salt, var 33 = address`. With no code at the address,
`CREATE2` the sweeper there. -/
def fFnEnsureDeployed : EvmFn := {
  name := "_ensureDeployed"
  body := whenDo (eIsZero (eExtCodeSize (getVar 33))) (seqList [
    fWriteInitCode,
    setVar 36 (eCreate2 (pushNat 0) (pushNat fInitBase) (pushNat sweeperInitCode.length) (getVar 32)),
    require (eEq (getVar 36) (getVar 33)) "DeployFailed()"
  ])
}

/-- `fn[3] = _command`: `var 32 = sweeper, var 33 = token, var 34 = to` -> `var 47` = amount the
sweeper moved. A sweeper revert is re-raised. -/
def fFnCommand : EvmFn := {
  name := "_command"
  body := seqList [
    mstore (pushNat 0x1000) (getVar 33),
    mstore (pushNat 0x1020) (getVar 34),
    setVar 36 (eCall eGas (getVar 32) (pushNat 0) (pushNat 0x1000) (pushNat 64) (pushNat 0x3000) (pushNat 32)),
    bubbleRevertIfZero 36,
    require (eGe eReturndataSize (pushNat 32)) "TransferFailed()",
    setVar 47 (eMload (pushNat 0x3000))
  ]
}

/-- `fn[4] = _balanceOf`: `var 32 = token` -> `var 47 = token.balanceOf(this)`. -/
def fFnBalanceOf : EvmFn := {
  name := "_balanceOf"
  body := seqList [
    mstore (pushNat 0x1000) (pushWord (abiSelectorLeftWord "balanceOf(address)")),
    mstore (pushNat 0x1004) eAddress,
    mstore (pushNat 0x3000) (pushNat 0),
    setVar 36 (eStaticCall eGas (getVar 32) (pushNat 0x1000) (pushNat 36) (pushNat 0x3000) (pushNat 32)),
    require (eAnd (getVar 36) (eGe eReturndataSize (pushNat 32))) "TransferFailed()",
    setVar 47 (eMload (pushNat 0x3000))
  ]
}

/-- `fn[5] = _tokenCall2`: `var 32 = token, var 33 = selector word, var 34 = a, var 35 = b`: call
`token.f(a, b)`; require success and either no return data or `true`. -/
def fFnTokenCall2 : EvmFn := {
  name := "_tokenCall2"
  body := seqList [
    mstore (pushNat 0x1000) (getVar 33),
    mstore (pushNat 0x1004) (getVar 34),
    mstore (pushNat 0x1024) (getVar 35),
    mstore (pushNat 0x3000) (pushNat 0),
    setVar 36 (eCall eGas (getVar 32) (pushNat 0) (pushNat 0x1000) (pushNat 68) (pushNat 0x3000) (pushNat 32)),
    require
      (eAnd (getVar 36)
        (eOr (eIsZero eReturndataSize)
          (eAnd (eGe eReturndataSize (pushNat 32)) (eEq (eMload (pushNat 0x3000)) (pushNat 1)))))
      "TransferFailed()"
  ]
}

def fFnIdxSaltAt : Nat := 0
def fFnIdxSweeperOf : Nat := 1
def fFnIdxEnsureDeployed : Nat := 2
def fFnIdxCommand : Nat := 3
def fFnIdxBalanceOf : Nat := 4
def fFnIdxTokenCall2 : Nat := 5

/-- Acquire the factory mode mutex (`Reentrancy()` if any factory operation is running). -/
def fAcquire : EvmStmt :=
  seqList [
    require (eIsZero (eTload (pushNat fTSlotMode))) "Reentrancy()",
    tstore (pushNat fTSlotMode) (pushNat 1)
  ]

def fRelease : EvmStmt := tstore (pushNat fTSlotMode) (pushNat 0)

/-! ## 3. Entrypoints -/

/-- `sweepEth(address,bytes32,bytes32,bytes24,uint128,address,uint128)` -> `(uint32 leafIndex,
bytes32 cm, uint128 deposited)`. `P` at `4`, `relayerFee` at `196`. -/
evm_fn fSweepEthBody := {
  require_calldata_min! 228;
  require! eLe (eCalldataLoad (pushNat 196)) (eCalldataLoad (pushNat 132)) else revert "RelayerFeeAboveCap()";
  let_abi_u128 fee @ 196;
  let_sub! salt := fFnIdxSaltAt (pushNat 4);
  let_sub! sweeper := fFnIdxSweeperOf (salt);
  call_sub! fFnIdxEnsureDeployed (salt, sweeper);
  let_var before := eSelfBalance;
  tstore[pushNat fTSlotExpected] := sweeper;
  call_sub! fFnIdxCommand (sweeper, pushNat 0, eAddress);
  tstore[pushNat fTSlotExpected] := pushNat 0;
  let_var amount := eSub eSelfBalance before;
  require! eAnd (eGt amount fee) (eIsZero (eShr amount (pushNat 128))) else revert "ZeroAmount()";
  let_var net := eSub amount fee;
  mstore[pushNat 0x1000] := pushWord (abiSelectorLeftWord "depositEth(bytes32,bytes32,bytes24)");
  mstore[pushNat 0x1004] := cd[pushNat 36];
  mstore[pushNat 0x1024] := cd[pushNat 68];
  mstore[pushNat 0x1044] := cd[pushNat 100];
  let_var ok := eCall eGas (eCalldataLoad (pushNat 4)) net (pushNat 0x1000) (pushNat 100) (pushNat 0x3000) (pushNat 64);
  raw! (bubbleRevertIfZero ok.slot);
  require! eGe eReturndataSize (pushNat 64) else revert "TransferFailed()";
  let_var leafIdx := mload[pushNat 0x3000];
  let_var cm := mload[pushNat 0x3020];
  when! fee => {
    ok := eCall eGas eCaller fee (pushNat 0) (pushNat 0) (pushNat 0) (pushNat 0);
    require! ok else revert "TransferFailed()";
  }
  emit_event! "DepositSwept(address,address,bytes32,address,uint128,uint128,uint32)"
    [sweeper, cd[pushNat 4], cm] [pushNat 0, net, fee, leafIdx];
  raw! fRelease;
  return_words! [leafIdx, cm, net];
}

def fSweepEth : EvmStmt := seqList [vRequireNonPayable, fAcquire, fSweepEthBody]

/-- `sweepErc20(address,address,bytes32,bytes32,bytes24,uint128,address,uint128)` ->
`(uint32 leafIndex, bytes32 cm, uint128 deposited)`. `token` at `4`, `P` at `36`, `relayerFee`
at `228`. The amount is the factory's measured balance increase. -/
evm_fn fSweepErc20Body := {
  require_calldata_min! 260;
  require! eLe (eCalldataLoad (pushNat 228)) (eCalldataLoad (pushNat 164)) else revert "RelayerFeeAboveCap()";
  let_abi_u128 fee @ 228;
  let_abi_u160 token @ 4;
  require! token else revert "InvalidTerms()";
  let_sub! salt := fFnIdxSaltAt (pushNat 36);
  let_sub! sweeper := fFnIdxSweeperOf (salt);
  call_sub! fFnIdxEnsureDeployed (salt, sweeper);
  let_sub! before := fFnIdxBalanceOf (token);
  call_sub! fFnIdxCommand (sweeper, token, eAddress);
  let_sub! after := fFnIdxBalanceOf (token);
  require! eGe after before else revert "TransferFailed()";
  let_var amount := eSub after before;
  require! eAnd (eGt amount fee) (eIsZero (eShr amount (pushNat 128))) else revert "ZeroAmount()";
  let_var net := eSub amount fee;
  let_var vault := cd[pushNat 36];
  call_sub! fFnIdxTokenCall2 (token, pushWord (abiSelectorLeftWord "approve(address,uint256)"), vault, net);
  mstore[pushNat 0x1000] := pushWord (abiSelectorLeftWord "depositErc20(address,uint128,bytes32,bytes32,bytes24)");
  mstore[pushNat 0x1004] := token;
  mstore[pushNat 0x1024] := net;
  mstore[pushNat 0x1044] := cd[pushNat 68];
  mstore[pushNat 0x1064] := cd[pushNat 100];
  mstore[pushNat 0x1084] := cd[pushNat 132];
  let_var ok := eCall eGas vault (pushNat 0) (pushNat 0x1000) (pushNat 164) (pushNat 0x3000) (pushNat 64);
  raw! (bubbleRevertIfZero ok.slot);
  require! eGe eReturndataSize (pushNat 64) else revert "TransferFailed()";
  let_var leafIdx := mload[pushNat 0x3000];
  let_var cm := mload[pushNat 0x3020];
  when! fee => {
    call_sub! fFnIdxTokenCall2 (token, pushWord (abiSelectorLeftWord "transfer(address,uint256)"), eCaller, fee);
  }
  emit_event! "DepositSwept(address,address,bytes32,address,uint128,uint128,uint32)"
    [sweeper, vault, cm] [token, net, fee, leafIdx];
  raw! fRelease;
  return_words! [leafIdx, cm, net];
}

def fSweepErc20 : EvmStmt := seqList [vRequireNonPayable, fAcquire, fSweepErc20Body]

/-- `rescueEth(address,address,bytes32,bytes32,bytes24,uint128,address)` -> `uint256`: `to` at
`4`, `P` at `36` (`rescuer` at `196`). Only the bound rescuer. -/
evm_fn fRescueEthBody := {
  require_calldata_min! 228;
  require! eEq eCaller (eCalldataLoad (pushNat 196)) else revert "UnauthorizedRescuer()";
  let_abi_u160 to @ 4;
  let_sub! salt := fFnIdxSaltAt (pushNat 36);
  let_sub! sweeper := fFnIdxSweeperOf (salt);
  call_sub! fFnIdxEnsureDeployed (salt, sweeper);
  let_sub! moved := fFnIdxCommand (sweeper, pushNat 0, to);
  require! moved else revert "ZeroAmount()";
  emit_event! "Rescued(address,address,address,uint256)" [sweeper, pushNat 0, to] [moved];
  raw! fRelease;
  return_words! [moved];
}

def fRescueEth : EvmStmt := seqList [vRequireNonPayable, fAcquire, fRescueEthBody]

/-- `rescueErc20(address,address,address,bytes32,bytes32,bytes24,uint128,address)` -> `uint256`:
`token` at `4`, `to` at `36`, `P` at `68` (`rescuer` at `228`). Only the bound rescuer. -/
evm_fn fRescueErc20Body := {
  require_calldata_min! 260;
  require! eEq eCaller (eCalldataLoad (pushNat 228)) else revert "UnauthorizedRescuer()";
  let_abi_u160 token @ 4;
  require! token else revert "InvalidTerms()";
  let_abi_u160 to @ 36;
  let_sub! salt := fFnIdxSaltAt (pushNat 68);
  let_sub! sweeper := fFnIdxSweeperOf (salt);
  call_sub! fFnIdxEnsureDeployed (salt, sweeper);
  let_sub! moved := fFnIdxCommand (sweeper, token, to);
  require! moved else revert "ZeroAmount()";
  emit_event! "Rescued(address,address,address,uint256)" [sweeper, token, to] [moved];
  raw! fRelease;
  return_words! [moved];
}

def fRescueErc20 : EvmStmt := seqList [vRequireNonPayable, fAcquire, fRescueErc20Body]

/-- Plain ETH is accepted only from the sweeper being swept, mid-sweep. -/
def fFallback : EvmStmt :=
  ifThenElse
    (eAnd (eNe (eTload (pushNat fTSlotExpected)) (pushNat 0)) (eEq eCaller (eTload (pushNat fTSlotExpected))))
    stopOk
    (revertErr "UnknownSelector()")

def dreggFiDepositFactoryProg : EvmProg := {
  fns := #[fFnSaltAt, fFnSweeperOf, fFnEnsureDeployed, fFnCommand, fFnBalanceOf, fFnTokenCall2]
  main := selectorDispatch [
    ("sweepErc20(address,address,bytes32,bytes32,bytes24,uint128,address,uint128)", fSweepErc20),
    ("sweepEth(address,bytes32,bytes32,bytes24,uint128,address,uint128)", fSweepEth),
    ("predictDepositAddress(address,bytes32,bytes32,bytes24,uint128,address)", evm_block {
      require_non_payable! "TransferFailed()";
      require_calldata_min! 196;
      let_sub! salt := fFnIdxSaltAt (pushNat 4);
      let_sub! sweeper := fFnIdxSweeperOf (salt);
      return_words! [sweeper];
    }),
    ("depositSalt(address,bytes32,bytes32,bytes24,uint128,address)", evm_block {
      require_non_payable! "TransferFailed()";
      require_calldata_min! 196;
      let_sub! salt := fFnIdxSaltAt (pushNat 4);
      return_words! [salt];
    }),
    ("sweeperInitCodeHash()", seqList [vRequireNonPayable, returnWords [pushWord sweeperInitCodeHash]]),
    ("rescueErc20(address,address,address,bytes32,bytes32,bytes24,uint128,address)", fRescueErc20),
    ("rescueEth(address,address,bytes32,bytes32,bytes24,uint128,address)", fRescueEth)
  ] fFallback
}

/-! ## 4. Size, refinement, guards -/

-- The factory compiles inside `10 KiB`, the sweeper inside `512 B`.
#guard match dreggFiDepositFactoryProg.compile with
  | .ok c => c.size ≤ 10240
  | .error _ => false
#guard sweeperRuntime.size ≤ 512

/-- The emitted `DreggFiDepositFactory.bin` refines `dreggFiDepositFactoryProg` under `Jaune`. -/
theorem dreggFiDepositFactory_refine (code : ByteArray)
    (hComp : EvmProg.compile dreggFiDepositFactoryProg = .ok code)
    (f : Jaune.Frame) (hCode : f.message.context.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    (Jaune.Frame.run ⟨0, f.message.context, s⟩ >>= Jaune.settle f) =
      (dreggFiDepositFactoryProg.eval f.message.context s >>= Jaune.settle f) :=
  evmCompile_sound_jaune dreggFiDepositFactoryProg code hComp f hCode s hEmpty

theorem dreggFiDepositFactory_refine_entered (code : ByteArray)
    (hComp : EvmProg.compile dreggFiDepositFactoryProg = .ok code)
    (f : Jaune.Frame) (r : Jaune.Frame.Running)
    (hEnter : Jaune.enter f = .run r) (hCode : f.message.context.code = code) :
    (Jaune.Frame.run r >>= Jaune.settle f) =
      (dreggFiDepositFactoryProg.eval r.context r.state >>= Jaune.settle f) :=
  evmCompile_sound_jaune_entered dreggFiDepositFactoryProg code hComp f r hEnter hCode

theorem dreggFiDepositFactory_refine_exit (code : ByteArray)
    (hComp : dreggFiDepositFactoryProg.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (dreggFiDepositFactoryProg.eval ctx s) :=
  evmCompile_sound_jaune_exit dreggFiDepositFactoryProg code hComp ctx hCode s hEmpty

/-- The sweeper's deployed runtime is exactly `sweeperRuntime` (the creation code copies it
verbatim), so it refines `dreggFiDepositSweeperProg` from any call frame. -/
theorem dreggFiDepositSweeper_refine_entered (code : ByteArray)
    (hComp : EvmProg.compile dreggFiDepositSweeperProg = .ok code)
    (f : Jaune.Frame) (r : Jaune.Frame.Running)
    (hEnter : Jaune.enter f = .run r) (hCode : f.message.context.code = code) :
    (Jaune.Frame.run r >>= Jaune.settle f) =
      (dreggFiDepositSweeperProg.eval r.context r.state >>= Jaune.settle f) :=
  evmCompile_sound_jaune_entered dreggFiDepositSweeperProg code hComp f r hEnter hCode

/-- No sweep or rescue body runs while a factory operation is in progress. -/
theorem fAcquire_reverts_on_reentrancy (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) :
    EvmHaltsWhen fns ctx rank hidden
      (fun s => (s.world.transientStorage.getD ctx.recipient .empty).get
        (Jaune.Nat.toU256 fTSlotMode) ≠ 0)
      IsRevertOrHalt fAcquire := by
  unfold fAcquire fTSlotMode
  evm_vcgen

/-- Sweeps and rescues take no ETH from their caller. -/
theorem fSweepEth_reverts_on_value (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) (hVal : ctx.value ≠ 0) :
    EvmHaltsWhen fns ctx rank hidden (fun _ => True) IsRevertOrHalt fSweepEth := by
  unfold fSweepEth vRequireNonPayable
  evm_vcgen

theorem fSweepErc20_reverts_on_value (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) (hVal : ctx.value ≠ 0) :
    EvmHaltsWhen fns ctx rank hidden (fun _ => True) IsRevertOrHalt fSweepErc20 := by
  unfold fSweepErc20 vRequireNonPayable
  evm_vcgen

theorem fRescueEth_reverts_on_value (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) (hVal : ctx.value ≠ 0) :
    EvmHaltsWhen fns ctx rank hidden (fun _ => True) IsRevertOrHalt fRescueEth := by
  unfold fRescueEth vRequireNonPayable
  evm_vcgen

theorem fRescueErc20_reverts_on_value (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) (hVal : ctx.value ≠ 0) :
    EvmHaltsWhen fns ctx rank hidden (fun _ => True) IsRevertOrHalt fRescueErc20 := by
  unfold fRescueErc20 vRequireNonPayable
  evm_vcgen

/-! ## 5. The sweep split -/

/-- What a sweep does with `amount` received under `(fee, cap)`: `none` is a revert, `some (paid,
deposited)` the relayer payment and the deposit. Mirrors the guards of `fSweepEthBody` /
`fSweepErc20Body`: `fee ≤ cap`, `fee < amount < 2^128`. -/
def sweepSplit (amount fee cap : Nat) : Option (Nat × Nat) :=
  if fee ≤ cap ∧ fee < amount ∧ amount < 2 ^ 128 then some (fee, amount - fee) else none

/-- A sweep never pays the relayer more than the bound cap, deposits something, and loses nothing. -/
theorem sweepSplit_sound {amount fee cap paid dep : Nat}
    (h : sweepSplit amount fee cap = some (paid, dep)) :
    paid ≤ cap ∧ 0 < dep ∧ paid + dep = amount ∧ dep < 2 ^ 128 := by
  unfold sweepSplit at h
  split at h
  · rename_i hc
    obtain ⟨h1, h2, h3⟩ := hc
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    omega
  · cases h

/-- Over the cap, or with nothing left to deposit, the sweep reverts. -/
theorem sweepSplit_none_iff (amount fee cap : Nat) :
    sweepSplit amount fee cap = none ↔ (cap < fee ∨ amount ≤ fee ∨ 2 ^ 128 ≤ amount) := by
  unfold sweepSplit
  split
  · rename_i hc; simp only [reduceCtorEq, false_iff, not_or, Nat.not_lt]; omega
  · rename_i hc; simp only [true_iff]; omega

end Dreggference.Evm

#assert_std_axioms
  Dreggference.Evm.dreggFiDepositFactory_refine
  Dreggference.Evm.dreggFiDepositFactory_refine_entered
  Dreggference.Evm.dreggFiDepositFactory_refine_exit
  Dreggference.Evm.dreggFiDepositSweeper_refine_entered
  Dreggference.Evm.fAcquire_reverts_on_reentrancy
  Dreggference.Evm.fSweepEth_reverts_on_value
  Dreggference.Evm.fSweepErc20_reverts_on_value
  Dreggference.Evm.fRescueEth_reverts_on_value
  Dreggference.Evm.fRescueErc20_reverts_on_value
  Dreggference.Evm.sweepSplit_sound
  Dreggference.Evm.sweepSplit_none_iff
