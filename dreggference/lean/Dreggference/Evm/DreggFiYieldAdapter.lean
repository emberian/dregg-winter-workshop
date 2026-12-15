-- SPDX-License-Identifier: AGPL-3.0-or-later
import Dreggference.Evm.CompileSound
import Dreggference.Evm.Tactics
import Dreggference.Evm.DreggFiVaultCrossChain
import Dsig.Tactics.StdAxioms

/-!
# `DreggFiYieldAdapter`: Aave V3 yield-bearing shielded positions for `DreggFiVault`

One adapter instance serves one Aave V3 market `(token, aavePool, aToken)`. The adapter is itself
an ERC-20 share token, and `DreggFiVault` holds those shares exactly as it holds any ERC-20: a
yield-bearing shielded note is a `DRGPOOL5` note whose asset is the adapter,
`assetId = bytes32(uint160(adapter))`. The vault bytecode and the `Pool5` circuits are unchanged;
a note's `pub_asset` already names any ERC-20, and the adapter is one.

Shares are backed pro rata by the adapter's `aToken` balance `T`, which grows as Aave accrues
interest. With `S` shares outstanding and the virtual offset `V = 10^6`,

* depositing `a` underlying mints `a * (S + V) / (T + V)` shares (`sharesForDeposit`), and
* burning `s` shares pays `s * (T + V) / (S + V)` underlying (`assetsForShares`),

both rounded down, toward the share holders who stay. The `V` virtual shares own a share of every
donation, so inflating the share price against a later depositor costs the attacker about `10^6`
times what the victim can lose (`sharesForDeposit_pos_iff`, `naive_share_price_inflation_takes_deposit`).

## Entrypoints (all state-changing ones under one EIP-1153 `TSTORE` mode mutex)

* `depositYieldAave(amount, ownerRoot, appTag, salt, minShares)`: pull `amount` of the underlying,
  `IPool.supply` it, mint shares from the measured `aToken` increase, and deposit the shares into
  `DreggFiVault` as a shielded note (`depositErc20(adapter, shares, ...)`).
* `withdrawYieldAave(SpendParams, proof, receiver)`: run `DreggFiVault.spendPrivate` paying
  `pubOut` shares to the adapter, burn them, and `IPool.withdraw` the underlying with its accrued
  interest straight to `receiver`. The spend's `memoHash` must equal `exitMemoHash(receiver)`, so
  the proof fixes the receiver; the adapter refuses incoming share transfers outside its own
  exits, so submitting the same spend to the vault directly reverts and burns no nullifier.
* `convertIdleToYield` / `convertYieldToIdle(FlashFillParams, proof)`: the adapter is the flash
  solver of a `CoReceipt` order selling the underlying for shares (or shares for the underlying).
  The fill proof names the solver, and the solver callback only runs inside the adapter's own
  `convert*` call, so a shielded idle note becomes a shielded yield note at the exact share price.
* `redeem(shares, receiver)`: burn publicly held shares.
-/

namespace Dreggference.Evm

set_option autoImplicit false

open EvmDsl Elab Tactics

/-! ## 1. Share arithmetic -/

/-- Virtual share and virtual asset offset (`10^6`). -/
def yVirtualOffset : Nat := 1000000

/-- Shares minted for a deposit of `a` when `S` shares are backed by `T` underlying. -/
def sharesForDeposit (a S T : Nat) : Nat := a * (S + yVirtualOffset) / (T + yVirtualOffset)

/-- Underlying paid for burning `s` of `S` shares backed by `T`. -/
def assetsForShares (s S T : Nat) : Nat := s * (T + yVirtualOffset) / (S + yVirtualOffset)

/-- **Depositing and immediately burning never profits.** -/
theorem deposit_then_exit_le (a S T : Nat) :
    assetsForShares (sharesForDeposit a S T) (S + sharesForDeposit a S T) (T + a) ≤ a := by
  unfold assetsForShares
  generalize hs : sharesForDeposit a S T = s
  have hfl : s * (T + yVirtualOffset) ≤ a * (S + yVirtualOffset) := by
    rw [← hs]; unfold sharesForDeposit; exact Nat.div_mul_le_self _ _
  apply Nat.div_le_of_le_mul
  have e1 : s * (T + a + yVirtualOffset) = s * (T + yVirtualOffset) + s * a := by
    rw [show T + a + yVirtualOffset = (T + yVirtualOffset) + a by omega, Nat.mul_add]
  have e2 : (S + s + yVirtualOffset) * a = a * (S + yVirtualOffset) + s * a := by
    rw [show S + s + yVirtualOffset = (S + yVirtualOffset) + s by omega, Nat.add_mul,
      Nat.mul_comm (S + yVirtualOffset) a]
  rw [e1, e2]
  exact Nat.add_le_add_right hfl _

/-- While shares never outnumber the underlying (`S ≤ T`), a deposit keeps it so. -/
theorem deposit_keeps_backed (a S T : Nat) (hST : S ≤ T) :
    S + sharesForDeposit a S T ≤ T + a := by
  have : sharesForDeposit a S T ≤ a := by
    unfold sharesForDeposit
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right a (by omega)
  omega

/-- While `S ≤ T`, every exit is payable from the backing and keeps `S ≤ T`. -/
theorem exit_payable_and_keeps_backed (s S T : Nat) (hs : s ≤ S) (hST : S ≤ T) :
    assetsForShares s S T ≤ s + (T - S) ∧ S - s ≤ T - assetsForShares s S T := by
  have key : assetsForShares s S T ≤ s + (T - S) := by
    unfold assetsForShares
    apply Nat.div_le_of_le_mul
    -- s * (T + V) = s * (S + V) + s * (T - S) ≤ (S + V) * s + (S + V) * (T - S)
    have e1 : s * (T + yVirtualOffset) = s * (S + yVirtualOffset) + s * (T - S) := by
      rw [← Nat.mul_add]; congr 1; omega
    rw [e1, Nat.mul_add (S + yVirtualOffset), Nat.mul_comm (S + yVirtualOffset) s]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  exact ⟨key, by omega⟩

/-- **The virtual offset prices share inflation.** A deposit of `a` mints a share exactly when
`T + V ≤ a * (S + V)`; to round a victim's deposit down to nothing, the backing must exceed
`a * (S + V) - V`, about `10^6 * a` when the attacker holds a single share. -/
theorem sharesForDeposit_pos_iff (a S T : Nat) :
    0 < sharesForDeposit a S T ↔ T + yVirtualOffset ≤ a * (S + yVirtualOffset) := by
  unfold sharesForDeposit
  have hpos : 0 < T + yVirtualOffset := by unfold yVirtualOffset; omega
  rw [Nat.div_pos_iff]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨hpos, h⟩

/-- Products the contract computes never wrap `2^256` under its guards: a minted-share product has
`delta < 2^128` and `S < 2^127`; an exit product has `s ≤ S < 2^127` and `T < 2^128`. -/
theorem shareMath_no_wrap (x y : Nat) (hx : x < 2 ^ 128) (hy : y < 2 ^ 127) :
    x * (y + yVirtualOffset) < 2 ^ 256 ∧ y * (x + yVirtualOffset) < 2 ^ 256 := by
  have hV : yVirtualOffset < 2 ^ 126 := by unfold yVirtualOffset; decide
  have h1 : y + yVirtualOffset < 2 ^ 128 := by omega
  have h2 : x + yVirtualOffset < 2 ^ 129 := by omega
  constructor
  · calc x * (y + yVirtualOffset) < 2 ^ 128 * 2 ^ 128 :=
          Nat.mul_lt_mul'' hx h1
      _ = 2 ^ 256 := by decide
  · calc y * (x + yVirtualOffset) < 2 ^ 127 * 2 ^ 129 :=
          Nat.mul_lt_mul'' hy h2
      _ = 2 ^ 256 := by decide

/-- The donation attack against the adapter: the attacker deposits `1` (one share), donates
`10^6` straight to the adapter's `aToken` balance, and a victim deposits `100,000`. The victim
gets `50,000` shares that redeem for `99,999`; the attacker's one share redeems for `1`. -/
theorem donation_attack_victim_kept :
    let S1 := sharesForDeposit 1 0 0
    let T1 := 1 + 1000000
    let v := sharesForDeposit 100000 S1 T1
    S1 = 1 ∧ v = 50000 ∧
      assetsForShares v (S1 + v) (T1 + 100000) = 99999 ∧
      assetsForShares S1 (S1 + v) (T1 + 100000) = 1 := by
  decide

/-- **Without the offset, the same donation takes the victim's whole deposit.** The naive
first-depositor rule (`a` shares on an empty vault, else `a * S / T`) mints the victim `0` shares
and the attacker's one share then owns all `1,100,001` underlying. -/
theorem naive_share_price_inflation_takes_deposit :
    let naive (a S T : Nat) : Nat := if S = 0 then a else a * S / T
    let S1 := naive 1 0 0
    let T1 := 1 + 1000000
    naive 100000 S1 T1 = 0 ∧ S1 * (T1 + 100000) / S1 = 1100001 ∧
      0 < sharesForDeposit 100000 (sharesForDeposit 1 0 0) T1 := by
  decide

/-! ## 2. Storage, transient slots and modes -/

def ySlotInit        : Nat := 0
def ySlotVault       : Nat := 1
def ySlotToken       : Nat := 2
def ySlotPool        : Nat := 3
def ySlotAToken      : Nat := 4
def ySlotTotalSupply : Nat := 5
def yMapBalance      : Nat := 100
def yMapAllowance    : Nat := 101

/-- Transient mode slot: `0` idle, else the running operation. -/
def yTSlotMode      : Nat := 1
/-- Transient slot carrying what the flash callback delivered back to `convert*`. -/
def yTSlotDelivered : Nat := 2

def yModeGeneric     : Nat := 1
def yModeExit        : Nat := 2
def yModeIdleToYield : Nat := 3
def yModeYieldToIdle : Nat := 4

/-- Total shares stay below `2^127` (`shareMath_no_wrap`). -/
def yShareCap : Nat := 2 ^ 127

def yRequireInit : EvmStmt :=
  require (eEq (eSload (pushNat ySlotInit)) (pushNat 1)) "InvalidConfig()"

/-- Acquire the mode mutex: revert if any adapter operation is running, else record `mode`. -/
def yAcquireWith (mode : EvmStmt) : EvmStmt :=
  seqList [
    require (eIsZero (eTload (pushNat yTSlotMode))) "Reentrancy()",
    tstore (pushNat yTSlotMode) mode
  ]

def yGuardedWith (mode body : EvmStmt) : EvmStmt := .seq (yAcquireWith mode) body

def yGuarded (mode : Nat) (body : EvmStmt) : EvmStmt := yGuardedWith (pushNat mode) body

/-! ## 3. Subroutines

Argument registers are per subroutine; nested calls only reach `fns[0]` and `fns[1]`, which touch
nothing but vars `32`, `33`, `35` and `47`. Outbound token and pool calls use `0x0d00..0x0d84`
and return into `0x0de0`, clear of the entrypoint buffers at `0x1000`/`0x3000`. -/

def yFnIdxBalanceOfSelf  : Nat := 0
def yFnIdxTokenCall      : Nat := 1
def yFnIdxPullExact      : Nat := 2
def yFnIdxSupplyAndMint  : Nat := 3
def yFnIdxBurnAndWithdraw : Nat := 4
def yFnIdxMove           : Nat := 5

/-- `fn[0]`: `var 35 = erc20` → `var 47 = erc20.balanceOf(this)`, reverting at `≥ 2^128`. -/
def yFnBalanceOfSelf : EvmFn := {
  name := "_balanceOfSelf"
  body := seqList [
    mstore (pushNat 0x0d00) (pushWord (abiSelectorLeftWord "balanceOf(address)")),
    mstore (pushNat 0x0d04) eAddress,
    mstore (pushNat 0x0de0) (pushNat 0),
    setVar 47 (eStaticCall eGas (getVar 35) (pushNat 0x0d00) (pushNat 36) (pushNat 0x0de0) (pushNat 32)),
    require (eAnd (getVar 47) (eGe eReturndataSize (pushNat 32))) "TransferFailed()",
    setVar 47 (eMload (pushNat 0x0de0)),
    require (eIsZero (eShr (getVar 47) (pushNat 128))) "ShareMathOverflow()"
  ]
}

/-- `fn[1]`: call `var 32` with the `var 33` bytes at `0x0d00`; require success and either no
return data or a `true` word (ERC-20 `approve`/`transferFrom`, Aave `supply`). -/
def yFnTokenCall : EvmFn := {
  name := "_tokenCall"
  body := seqList [
    mstore (pushNat 0x0de0) (pushNat 0),
    setVar 47 (eCall eGas (getVar 32) (pushNat 0) (pushNat 0x0d00) (getVar 33) (pushNat 0x0de0) (pushNat 32)),
    require
      (eAnd (getVar 47)
        (eOr (eIsZero eReturndataSize)
          (eAnd (eGe eReturndataSize (pushNat 32)) (eEq (eMload (pushNat 0x0de0)) (pushNat 1)))))
      "TransferFailed()"
  ]
}

/-- `fn[2]`: `var 32 = from, var 33 = amount` → `var 47` = underlying received (balance delta,
at least `amount`). -/
def yFnPullExact : EvmFn := {
  name := "_pullExact"
  body := seqList [
    setVar 40 (getVar 32),
    setVar 41 (getVar 33),
    setVar 35 (eSload (pushNat ySlotToken)),
    .callFn yFnIdxBalanceOfSelf,
    setVar 42 (getVar 47),
    mstore (pushNat 0x0d00) (pushWord (abiSelectorLeftWord "transferFrom(address,address,uint256)")),
    mstore (pushNat 0x0d04) (getVar 40),
    mstore (pushNat 0x0d24) eAddress,
    mstore (pushNat 0x0d44) (getVar 41),
    setVar 32 (eSload (pushNat ySlotToken)),
    setVar 33 (pushNat 100),
    .callFn yFnIdxTokenCall,
    setVar 35 (eSload (pushNat ySlotToken)),
    .callFn yFnIdxBalanceOfSelf,
    require (eGe (getVar 47) (getVar 42)) "TransferFailed()",
    setVar 47 (eSub (getVar 47) (getVar 42)),
    require (eGe (getVar 47) (getVar 41)) "TransferFailed()"
  ]
}

/-- `fn[3]`: `var 32 = amount` of underlying held by the adapter → supply it to Aave and mint
`sharesForDeposit delta S T0` shares to the adapter, approved for the vault (`var 47`). -/
def yFnSupplyAndMint : EvmFn := {
  name := "_supplyAndMint"
  body := seqList [
    setVar 43 (getVar 32),
    setVar 35 (eSload (pushNat ySlotAToken)),
    .callFn yFnIdxBalanceOfSelf,
    setVar 44 (getVar 47), -- T0
    mstore (pushNat 0x0d00) (pushWord (abiSelectorLeftWord "approve(address,uint256)")),
    mstore (pushNat 0x0d04) (eSload (pushNat ySlotPool)),
    mstore (pushNat 0x0d24) (getVar 43),
    setVar 32 (eSload (pushNat ySlotToken)),
    setVar 33 (pushNat 68),
    .callFn yFnIdxTokenCall,
    mstore (pushNat 0x0d00) (pushWord (abiSelectorLeftWord "supply(address,uint256,address,uint16)")),
    mstore (pushNat 0x0d04) (eSload (pushNat ySlotToken)),
    mstore (pushNat 0x0d24) (getVar 43),
    mstore (pushNat 0x0d44) eAddress,
    mstore (pushNat 0x0d64) (pushNat 0),
    setVar 32 (eSload (pushNat ySlotPool)),
    setVar 33 (pushNat 132),
    .callFn yFnIdxTokenCall,
    setVar 35 (eSload (pushNat ySlotAToken)),
    .callFn yFnIdxBalanceOfSelf, -- T1
    require (eGe (getVar 47) (getVar 44)) "TransferFailed()",
    setVar 45 (eSload (pushNat ySlotTotalSupply)),
    setVar 46
      (eDiv (eMul (eSub (getVar 47) (getVar 44)) (eAdd (getVar 45) (pushNat yVirtualOffset)))
        (eAdd (getVar 44) (pushNat yVirtualOffset))),
    require (eNe (getVar 46) (pushNat 0)) "ZeroShares()",
    setVar 45 (eAdd (getVar 45) (getVar 46)),
    require (eLt (getVar 45) (pushNat yShareCap)) "ShareMathOverflow()",
    sstore (pushNat ySlotTotalSupply) (getVar 45),
    sstoreMap eAddress yMapBalance (eAdd (eSloadMap eAddress yMapBalance) (getVar 46)),
    sstore (eMapSlot2 eAddress (eSload (pushNat ySlotVault)) yMapAllowance) (getVar 46),
    emitEvent "Transfer(address,address,uint256)" [pushNat 0, eAddress] [getVar 46],
    setVar 47 (getVar 46)
  ]
}

/-- `fn[4]`: `var 32 = shares, var 33 = from, var 34 = receiver` → burn `shares` held by `from`
and `IPool.withdraw` `assetsForShares shares S T` underlying to `receiver` (`var 47`). -/
def yFnBurnAndWithdraw : EvmFn := {
  name := "_burnAndWithdraw"
  body := seqList [
    setVar 41 (getVar 33),
    setVar 42 (getVar 32),
    setVar 43 (getVar 34),
    setVar 46 (eSloadMap (getVar 41) yMapBalance),
    require (eGe (getVar 46) (getVar 42)) "InsufficientShares()",
    sstoreMap (getVar 41) yMapBalance (eSub (getVar 46) (getVar 42)),
    setVar 35 (eSload (pushNat ySlotAToken)),
    .callFn yFnIdxBalanceOfSelf, -- T
    setVar 44 (eSload (pushNat ySlotTotalSupply)), -- S
    setVar 45
      (eDiv (eMul (getVar 42) (eAdd (getVar 47) (pushNat yVirtualOffset)))
        (eAdd (getVar 44) (pushNat yVirtualOffset))),
    require (eNe (getVar 45) (pushNat 0)) "ZeroAssets()",
    sstore (pushNat ySlotTotalSupply) (eSub (getVar 44) (getVar 42)),
    emitEvent "Transfer(address,address,uint256)" [getVar 41, pushNat 0] [getVar 42],
    mstore (pushNat 0x0d00) (pushWord (abiSelectorLeftWord "withdraw(address,uint256,address)")),
    mstore (pushNat 0x0d04) (eSload (pushNat ySlotToken)),
    mstore (pushNat 0x0d24) (getVar 45),
    mstore (pushNat 0x0d44) (getVar 43),
    mstore (pushNat 0x0de0) (pushNat 0),
    setVar 46 (eCall eGas (eSload (pushNat ySlotPool)) (pushNat 0) (pushNat 0x0d00) (pushNat 100) (pushNat 0x0de0) (pushNat 32)),
    require
      (eAnd (getVar 46) (eAnd (eGe eReturndataSize (pushNat 32)) (eEq (eMload (pushNat 0x0de0)) (getVar 45))))
      "TransferFailed()",
    setVar 47 (getVar 45)
  ]
}

/-- `fn[5]`: `var 32 = from, var 33 = to, var 34 = amount` share move. Shares sent to the adapter
itself are refused unless one of its exits is running (`yModeExit`, `yModeYieldToIdle`). -/
def yFnMove : EvmFn := {
  name := "_move"
  body := seqList [
    require (eNe (getVar 33) (pushNat 0)) "TransferFailed()",
    whenDo (eEq (getVar 33) eAddress)
      (require
        (eOr (eEq (eTload (pushNat yTSlotMode)) (pushNat yModeExit))
          (eEq (eTload (pushNat yTSlotMode)) (pushNat yModeYieldToIdle)))
        "UnauthorizedCaller()"),
    setVar 40 (eSloadMap (getVar 32) yMapBalance),
    require (eGe (getVar 40) (getVar 34)) "InsufficientShares()",
    sstoreMap (getVar 32) yMapBalance (eSub (getVar 40) (getVar 34)),
    sstoreMap (getVar 33) yMapBalance (eAdd (eSloadMap (getVar 33) yMapBalance) (getVar 34)),
    emitEvent "Transfer(address,address,uint256)" [getVar 32, getVar 33] [getVar 34]
  ]
}

/-! ## 4. Entrypoints -/

/-- `initialize(address,address,address,address)`: vault, underlying, Aave pool, aToken. -/
evm_fn yInitialize := {
  require_non_payable! "TransferFailed()";
  require_calldata_min! 132;
  require! eIsZero (eSload (pushNat ySlotInit)) else revert "InvalidConfig()";
  let_abi_u160 vault @ 4;
  let_abi_u160 token @ 36;
  let_abi_u160 pool @ 68;
  let_abi_u160 aToken @ 100;
  when! (eOr (eIsZero vault) (eOr (eIsZero token) (eOr (eIsZero pool) (eIsZero aToken)))) => {
    revert! "InvalidConfig()";
  }
  sstore[pushNat ySlotInit]   := pushNat 1;
  sstore[pushNat ySlotVault]  := vault;
  sstore[pushNat ySlotToken]  := token;
  sstore[pushNat ySlotPool]   := pool;
  sstore[pushNat ySlotAToken] := aToken;
  stop!;
}

/-- `depositYieldAave(uint128,bytes32,bytes32,bytes24,uint128)` → `(uint32 leafIdx, bytes32 cm,
uint128 shares)`. -/
evm_fn yDepositBody := {
  raw! yRequireInit;
  require_non_payable! "TransferFailed()";
  require_calldata_min! 164;
  let_abi_u128 amount @ 4;
  let_var ownerRoot := cd[pushNat 36];
  let_var appTag := cd[pushNat 68];
  let_abi_b24 salt @ 100;
  let_abi_u128 minShares @ 132;
  require! eNe amount (pushNat 0) else revert "ZeroAmount()";
  let_sub! received := yFnIdxPullExact (eCaller, amount);
  let_sub! shares := yFnIdxSupplyAndMint (received);
  require! eGe shares minShares else revert "SlippageExceeded()";
  mstore[pushNat 0x1000] := pushWord (abiSelectorLeftWord "depositErc20(address,uint128,bytes32,bytes32,bytes24)");
  mstore[pushNat 0x1004] := eAddress;
  mstore[pushNat 0x1024] := shares;
  mstore[pushNat 0x1044] := ownerRoot;
  mstore[pushNat 0x1064] := appTag;
  mstore[pushNat 0x1084] := salt;
  let_var ok := eCall eGas (eSload (pushNat ySlotVault)) (pushNat 0) (pushNat 0x1000) (pushNat 164) (pushNat 0x3000) (pushNat 64);
  raw! (bubbleRevertIfZero ok.slot);
  require! eGe eReturndataSize (pushNat 64) else revert "TransferFailed()";
  let_var leafIdx := mload[pushNat 0x3000];
  let_var cm := mload[pushNat 0x3020];
  emit_event! "YieldDeposit(address,bytes32,uint256,uint256)" [eCaller, cm] [received, shares];
  tstore[pushNat yTSlotMode] := pushNat 0;
  return_words! [leafIdx, cm, shares];
}

def yDeposit : EvmStmt := yGuarded yModeGeneric yDepositBody

/-- The `memoHash` a shielded exit to `receiver` must commit to. -/
def eExitMemoM (receiver : EvmStmt) : EvmExprM :=
  keccak_pack[
    ascii: "DRGPOS/AAVE3/EXIT/v1",
    addr: eAddress,
    addr: receiver
  ]

/-- `withdrawYieldAave(SpendParams,bytes,address)` → `uint256 assets`. `SpendParams` is the
`320`-byte static head at `4` (`pubAsset` `196`, `pubOut` `228`, `recipient` `260`, `memoHash`
`292`), the proof offset is at `324` and `receiver` at `356`. -/
evm_fn yWithdrawBody := {
  raw! yRequireInit;
  require_non_payable! "TransferFailed()";
  require_calldata_min! 420;
  let_abi_u128 pubOut @ 228;
  let_abi_u160 spendRecipient @ 260;
  let_var proofRelOff := cd[pushNat 324];
  let_abi_u160 receiver @ 356;
  require!
    (eAnd (eEq spendRecipient eAddress)
      (eAnd (eEq (eCalldataLoad (pushNat 196)) eAddress)
        (eAnd (eNe pubOut (pushNat 0)) (eNe receiver (pushNat 0)))))
    else revert "InvalidTerms()";
  let_var memo := eExitMemoM receiver;
  require! eEq (eCalldataLoad (pushNat 292)) memo else revert "MemoMismatch()";
  require!
    (eAnd (eGe proofRelOff (pushNat 384))
      (eAnd (eLe proofRelOff (pushNat 0x100000))
        (eLe (eAdd (pushNat 36) proofRelOff) eCalldataSize)))
    else revert "InvalidTerms()";
  let_var proofLen := eCalldataLoad (eAdd (pushNat 4) proofRelOff);
  require!
    (eAnd (eLe proofLen (pushNat vaultMaxProofBytes))
      (eLe (eAdd (eAdd (pushNat 36) proofRelOff) proofLen) eCalldataSize))
    else revert "InvalidTerms()";
  mstore[pushNat 0x1000] := pushWord (abiSelectorLeftWord "spendPrivate((bytes32,bytes32,bytes32,bytes32[3],bytes32,uint128,address,bytes32),bytes)");
  raw! (calldataCopy (pushNat 0x1004) (pushNat 4) (pushNat 320));
  mstore[pushNat 0x1144] := pushNat 352;
  mstore[eAdd (pushNat 0x1184) proofLen] := pushNat 0;
  raw! (calldataCopy (pushNat 0x1164) (eAdd (pushNat 4) proofRelOff) (eAdd (pushNat 32) proofLen));
  let_var before := sload_map[yMapBalance, eAddress];
  let_var ok := eCall eGas (eSload (pushNat ySlotVault)) (pushNat 0) (pushNat 0x1000)
    (eAdd (pushNat 0x184) (eMul (pushNat 32) (eDiv (eAdd proofLen (pushNat 31)) (pushNat 32))))
    (pushNat 0x3000) (pushNat 0);
  raw! (bubbleRevertIfZero ok.slot);
  require! eEq (eSub (eSloadMap eAddress yMapBalance) before) pubOut else revert "TransferFailed()";
  let_sub! assets := yFnIdxBurnAndWithdraw (pubOut, eAddress, receiver);
  emit_event! "YieldExit(address,address,uint256,uint256)" [eAddress, receiver] [pubOut, assets];
  tstore[pushNat yTSlotMode] := pushNat 0;
  return_words! [assets];
}

def yWithdraw : EvmStmt := yGuarded yModeExit yWithdrawBody

/-- `redeem(uint128,address)` → `uint256 assets`: burn the caller's public shares. -/
evm_fn yRedeemBody := {
  raw! yRequireInit;
  require_non_payable! "TransferFailed()";
  require_calldata_min! 68;
  let_abi_u128 shares @ 4;
  let_abi_u160 receiver @ 36;
  require! eAnd (eNe shares (pushNat 0)) (eNe receiver (pushNat 0)) else revert "ZeroAmount()";
  let_sub! assets := yFnIdxBurnAndWithdraw (shares, eCaller, receiver);
  emit_event! "YieldExit(address,address,uint256,uint256)" [eCaller, receiver] [shares, assets];
  tstore[pushNat yTSlotMode] := pushNat 0;
  return_words! [assets];
}

def yRedeem : EvmStmt := yGuarded yModeGeneric yRedeemBody

def yConvertYieldToIdleSig : String :=
  "convertYieldToIdle((bytes32,bytes32,(bytes32,bytes32,uint128,uint128,uint128,uint64,uint64,uint64,uint128,bytes32,bytes32,bytes32,bytes32),uint128,uint128,bytes32,bytes32),bytes)"

def yConvertIdleToYieldSig : String :=
  "convertIdleToYield((bytes32,bytes32,(bytes32,bytes32,uint128,uint128,uint128,uint64,uint64,uint64,uint128,bytes32,bytes32,bytes32,bytes32),uint128,uint128,bytes32,bytes32),bytes)"

/-- `convertIdleToYield` / `convertYieldToIdle(FlashFillParams,bytes)` → `(bytes32 lockKey,
uint256 delivered)`: forward to `DreggFiVault.flashBeginCoReceiptFill(fp, proof, this, "")`.
`FlashFillParams` is the `608`-byte static head at `4`; the proof offset is at `612`. -/
evm_fn yConvertBody := {
  raw! yRequireInit;
  require_non_payable! "TransferFailed()";
  require_calldata_min! 676;
  let_var proofRelOff := cd[pushNat 612];
  require!
    (eAnd (eGe proofRelOff (pushNat 640))
      (eAnd (eLe proofRelOff (pushNat 0x100000))
        (eLe (eAdd (pushNat 36) proofRelOff) eCalldataSize)))
    else revert "InvalidTerms()";
  let_var proofLen := eCalldataLoad (eAdd (pushNat 4) proofRelOff);
  require!
    (eAnd (eLe proofLen (pushNat vaultMaxProofBytes))
      (eLe (eAdd (eAdd (pushNat 36) proofRelOff) proofLen) eCalldataSize))
    else revert "InvalidTerms()";
  let_var padded := eMul (pushNat 32) (eDiv (eAdd proofLen (pushNat 31)) (pushNat 32));
  mstore[pushNat 0x1000] := pushWord (abiSelectorLeftWord "flashBeginCoReceiptFill((bytes32,bytes32,(bytes32,bytes32,uint128,uint128,uint128,uint64,uint64,uint64,uint128,bytes32,bytes32,bytes32,bytes32),uint128,uint128,bytes32,bytes32),bytes,address,bytes)");
  raw! (calldataCopy (pushNat 0x1004) (pushNat 4) (pushNat 608));
  mstore[pushNat 0x1264] := pushNat 704;
  mstore[pushNat 0x1284] := eAddress;
  mstore[pushNat 0x12a4] := eAdd (pushNat 736) padded;
  mstore[eAdd (pushNat 0x12e4) proofLen] := pushNat 0;
  mstore[eAdd (pushNat 0x12e4) padded] := pushNat 0;
  raw! (calldataCopy (pushNat 0x12c4) (eAdd (pushNat 4) proofRelOff) (eAdd (pushNat 32) proofLen));
  let_var ok := eCall eGas (eSload (pushNat ySlotVault)) (pushNat 0) (pushNat 0x1000)
    (eAdd (pushNat 772) padded) (pushNat 0x3000) (pushNat 32);
  raw! (bubbleRevertIfZero ok.slot);
  require! eGe eReturndataSize (pushNat 32) else revert "TransferFailed()";
  let_var lockKey := mload[pushNat 0x3000];
  let_var delivered := tload[pushNat yTSlotDelivered];
  tstore[pushNat yTSlotDelivered] := pushNat 0;
  emit_event! "YieldConvert(bytes32,uint256,uint256,uint256)" [lockKey]
    [tload[pushNat yTSlotMode], cd[pushNat 516], delivered];
  tstore[pushNat yTSlotMode] := pushNat 0;
  return_words! [lockKey, delivered];
}

/-- Both `convert*` selectors share one body; the mode is `3` for idle → yield, `4` for
yield → idle. -/
def yConvert : EvmStmt :=
  yGuardedWith
    (eAdd (pushNat yModeIdleToYield) (eEq (getVar 0) (pushU32 (abiSelector32 yConvertYieldToIdleSig))))
    yConvertBody

/-- `onDreggFiFlashFill(bytes32,bytes32,uint128,bytes32,uint128,bytes)`: the vault's solver
callback, honoured only inside this adapter's own `convert*` call. -/
evm_fn yOnFlashFill := {
  raw! yRequireInit;
  require_non_payable! "TransferFailed()";
  let_var mode := tload[pushNat yTSlotMode];
  require!
    (eAnd (eEq eCaller (eSload (pushNat ySlotVault)))
      (eOr (eEq mode (pushNat yModeIdleToYield)) (eEq mode (pushNat yModeYieldToIdle))))
    else revert "UnauthorizedCaller()";
  require_calldata_min! 196;
  let_var lockKey := cd[pushNat 4];
  let_abi_u128 sold @ 68;
  let_var delivered := pushNat 0;
  if! eEq mode (pushNat yModeIdleToYield) => {
    require!
      (eAnd (eEq (eCalldataLoad (pushNat 36)) (eSload (pushNat ySlotToken)))
        (eEq (eCalldataLoad (pushNat 100)) eAddress))
      else revert "InvalidTerms()";
    let_sub! shares := yFnIdxSupplyAndMint (sold);
    delivered := shares;
  } else {
    require!
      (eAnd (eEq (eCalldataLoad (pushNat 36)) eAddress)
        (eEq (eCalldataLoad (pushNat 100)) (eSload (pushNat ySlotToken))))
      else revert "InvalidTerms()";
    let_sub! assets := yFnIdxBurnAndWithdraw (sold, eAddress, eAddress);
    mstore[pushNat 0x0d00] := pushWord (abiSelectorLeftWord "approve(address,uint256)");
    mstore[pushNat 0x0d04] := eSload (pushNat ySlotVault);
    mstore[pushNat 0x0d24] := assets;
    call_sub! yFnIdxTokenCall (eSload (pushNat ySlotToken), pushNat 68);
    delivered := assets;
  }
  tstore[pushNat yTSlotDelivered] := delivered;
  mstore[pushNat 0x1000] := pushWord (abiSelectorLeftWord "flashSettleCoReceiptFill(bytes32,uint128)");
  mstore[pushNat 0x1004] := lockKey;
  mstore[pushNat 0x1024] := delivered;
  let_var ok := eCall eGas (eSload (pushNat ySlotVault)) (pushNat 0) (pushNat 0x1000) (pushNat 68) (pushNat 0x3000) (pushNat 0);
  raw! (bubbleRevertIfZero ok.slot);
  stop!;
}

/-! ### ERC-20 share token -/

evm_fn yTransfer := {
  require_non_payable! "TransferFailed()";
  require_calldata_min! 68;
  let_abi_u160 to @ 4;
  call_sub! yFnIdxMove (eCaller, to, cd[pushNat 36]);
  return_words! [pushNat 1];
}

evm_fn yTransferFrom := {
  require_non_payable! "TransferFailed()";
  require_calldata_min! 100;
  let_abi_u160 src @ 4;
  let_abi_u160 to @ 36;
  let_var amount := cd[pushNat 68];
  let_var allowed := eSload (eMapSlot2 src eCaller yMapAllowance);
  when! eNot allowed => {
    require! eGe allowed amount else revert "InsufficientAllowance()";
    raw! (sstore (eMapSlot2 src eCaller yMapAllowance) (eSub allowed amount));
  }
  call_sub! yFnIdxMove (src, to, amount);
  return_words! [pushNat 1];
}

evm_fn yApprove := {
  require_non_payable! "TransferFailed()";
  require_calldata_min! 68;
  let_abi_u160 spender @ 4;
  raw! (sstore (eMapSlot2 eCaller spender yMapAllowance) (eCalldataLoad (pushNat 36)));
  emit_event! "Approval(address,address,uint256)" [eCaller, spender] [cd[pushNat 36]];
  return_words! [pushNat 1];
}

/-! ### Views -/

/-- `totalAssets()` into `var 47`. -/
def yTotalAssetsToVar47 : EvmStmt :=
  seqList [setVar 35 (eSload (pushNat ySlotAToken)), .callFn yFnIdxBalanceOfSelf]

def yViewRoutes : List (String × EvmStmt) := [
  ("totalSupply()", returnWords [eSload (pushNat ySlotTotalSupply)]),
  ("totalAssets()", seqList [yTotalAssetsToVar47, returnWords [getVar 47]]),
  ("asset()", returnWords [eSload (pushNat ySlotToken)]),
  ("vault()", returnWords [eSload (pushNat ySlotVault)]),
  ("aavePool()", returnWords [eSload (pushNat ySlotPool)]),
  ("aToken()", returnWords [eSload (pushNat ySlotAToken)]),
  ("VIRTUAL_OFFSET()", returnWords [pushNat yVirtualOffset]),
  ("allowance(address,address)", evm_block {
    require_calldata_min! 68;
    let_abi_u160 owner @ 4;
    let_abi_u160 spender @ 36;
    return_words! [eSload (eMapSlot2 owner spender yMapAllowance)];
  }),
  ("convertToShares(uint256)", evm_block {
    require_calldata_min! 36;
    let_abi_u128 assets @ 4;
    raw! yTotalAssetsToVar47;
    return_words! [eDiv (eMul assets (eAdd (eSload (pushNat ySlotTotalSupply)) (pushNat yVirtualOffset)))
      (eAdd (getVar 47) (pushNat yVirtualOffset))];
  }),
  ("convertToAssets(uint256)", evm_block {
    require_calldata_min! 36;
    let_var shares := cd[pushNat 4];
    require! eLt shares (pushNat yShareCap) else revert "ShareMathOverflow()";
    raw! yTotalAssetsToVar47;
    return_words! [eDiv (eMul shares (eAdd (getVar 47) (pushNat yVirtualOffset)))
      (eAdd (eSload (pushNat ySlotTotalSupply)) (pushNat yVirtualOffset))];
  }),
  ("exitMemoHash(address)", evm_block {
    require_calldata_min! 36;
    let_abi_u160 receiver @ 4;
    return_words! [eExitMemoM receiver];
  })
]

/-- Single-source structured EVM program for `DreggFiYieldAdapter`. The share-token routes the
vault calls on every deposit and exit come first. -/
def dreggFiYieldAdapterProg : EvmProg := {
  fns := #[yFnBalanceOfSelf, yFnTokenCall, yFnPullExact, yFnSupplyAndMint, yFnBurnAndWithdraw, yFnMove]
  main := selectorDispatch ([
    ("balanceOf(address)", evm_block {
      require_calldata_min! 36;
      let_abi_u160 owner @ 4;
      return_words! [sload_map[yMapBalance, owner]];
    }),
    ("transferFrom(address,address,uint256)", yTransferFrom),
    ("transfer(address,uint256)", yTransfer),
    ("onDreggFiFlashFill(bytes32,bytes32,uint128,bytes32,uint128,bytes)", yOnFlashFill),
    ("depositYieldAave(uint128,bytes32,bytes32,bytes24,uint128)", yDeposit),
    ("withdrawYieldAave((bytes32,bytes32,bytes32,bytes32[3],bytes32,uint128,address,bytes32),bytes,address)",
      yWithdraw),
    ("redeem(uint128,address)", yRedeem),
    ("approve(address,uint256)", yApprove),
    ("initialize(address,address,address,address)", yInitialize)
  ] ++ yViewRoutes)
    (ifThenElse
      (eOr (eEq (getVar 0) (pushU32 (abiSelector32 yConvertIdleToYieldSig)))
           (eEq (getVar 0) (pushU32 (abiSelector32 yConvertYieldToIdleSig))))
      yConvert
      (revertErr "UnknownSelector()"))
}

/-! ## 5. Bytecode size and refinement -/

/-- Whatever `EvmProg.compile` returns fits the EIP-170 runtime cap. -/
theorem EvmProg.compile_size_le (prog : EvmProg) (code : ByteArray)
    (h : prog.compile = .ok code) : code.size ≤ maxCodeSize := by
  unfold EvmProg.compile at h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i hle
        cases h
        have := Nat.le_of_not_lt hle
        simp only [ByteArray.size, List.size_toArray, List.length_append, List.length_cons] at this ⊢
        omega

-- The adapter compiles, inside half of the EIP-170 cap.
#guard match dreggFiYieldAdapterProg.compile with
  | .ok c => c.size ≤ 12288
  | .error _ => false

/-- The emitted `DreggFiYieldAdapter.bin` refines `dreggFiYieldAdapterProg` under `Jaune`. -/
theorem dreggFiYieldAdapter_refine (code : ByteArray)
    (hComp : EvmProg.compile dreggFiYieldAdapterProg = .ok code)
    (f : Jaune.Frame) (hCode : f.message.context.code = code)
    (s : Jaune.Frame.State) (hEmpty : s.machine.stack = []) :
    (Jaune.Frame.run ⟨0, f.message.context, s⟩ >>= Jaune.settle f) =
      (dreggFiYieldAdapterProg.eval f.message.context s >>= Jaune.settle f) :=
  evmCompile_sound_jaune dreggFiYieldAdapterProg code hComp f hCode s hEmpty

/-- The emitted `DreggFiYieldAdapter.bin` refines `dreggFiYieldAdapterProg` from any
`Jaune.enter` call frame. -/
theorem dreggFiYieldAdapter_refine_entered (code : ByteArray)
    (hComp : EvmProg.compile dreggFiYieldAdapterProg = .ok code)
    (f : Jaune.Frame) (r : Jaune.Frame.Running)
    (hEnter : Jaune.enter f = .run r) (hCode : f.message.context.code = code) :
    (Jaune.Frame.run r >>= Jaune.settle f) =
      (dreggFiYieldAdapterProg.eval r.context r.state >>= Jaune.settle f) :=
  evmCompile_sound_jaune_entered dreggFiYieldAdapterProg code hComp f r hEnter hCode

/-- Observational-exit form, as `emit-dreggfi-evm`'s extra artifacts state it. -/
theorem dreggFiYieldAdapter_refine_exit (code : ByteArray)
    (hComp : dreggFiYieldAdapterProg.compile = .ok code)
    (ctx : Jaune.CallContext) (hCode : ctx.code = code) (s : Jaune.Frame.State)
    (hEmpty : s.machine.stack = []) :
    ExitObsEq (Jaune.Frame.run ⟨0, ctx, s⟩) (dreggFiYieldAdapterProg.eval ctx s) :=
  evmCompile_sound_jaune_exit dreggFiYieldAdapterProg code hComp ctx hCode s hEmpty

/-! ## 6. Reentrancy -/

/-- A guarded body never runs while the mode slot is set: the guard halts first. -/
theorem yGuardedWith_reverts_on_reentrancy (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) (mode body : EvmStmt) :
    EvmHaltsWhen fns ctx rank hidden
      (fun s => (s.world.transientStorage.getD ctx.recipient .empty).get
        (Jaune.Nat.toU256 yTSlotMode) ≠ 0)
      IsRevertOrHalt (yGuardedWith mode body) := by
  unfold yGuardedWith yAcquireWith yTSlotMode
  evm_vcgen

theorem yDeposit_reverts_on_reentrancy (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) :
    EvmHaltsWhen fns ctx rank hidden
      (fun s => (s.world.transientStorage.getD ctx.recipient .empty).get
        (Jaune.Nat.toU256 yTSlotMode) ≠ 0)
      IsRevertOrHalt yDeposit :=
  yGuardedWith_reverts_on_reentrancy fns ctx rank hidden _ _

theorem yWithdraw_reverts_on_reentrancy (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) :
    EvmHaltsWhen fns ctx rank hidden
      (fun s => (s.world.transientStorage.getD ctx.recipient .empty).get
        (Jaune.Nat.toU256 yTSlotMode) ≠ 0)
      IsRevertOrHalt yWithdraw :=
  yGuardedWith_reverts_on_reentrancy fns ctx rank hidden _ _

theorem yRedeem_reverts_on_reentrancy (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) :
    EvmHaltsWhen fns ctx rank hidden
      (fun s => (s.world.transientStorage.getD ctx.recipient .empty).get
        (Jaune.Nat.toU256 yTSlotMode) ≠ 0)
      IsRevertOrHalt yRedeem :=
  yGuardedWith_reverts_on_reentrancy fns ctx rank hidden _ _

theorem yConvert_reverts_on_reentrancy (fns : Array EvmFn) (ctx : Jaune.CallContext)
    (rank hidden : Nat) :
    EvmHaltsWhen fns ctx rank hidden
      (fun s => (s.world.transientStorage.getD ctx.recipient .empty).get
        (Jaune.Nat.toU256 yTSlotMode) ≠ 0)
      IsRevertOrHalt yConvert :=
  yGuardedWith_reverts_on_reentrancy fns ctx rank hidden _ _

end Dreggference.Evm

#assert_std_axioms
  Dreggference.Evm.deposit_then_exit_le
  Dreggference.Evm.deposit_keeps_backed
  Dreggference.Evm.exit_payable_and_keeps_backed
  Dreggference.Evm.sharesForDeposit_pos_iff
  Dreggference.Evm.shareMath_no_wrap
  Dreggference.Evm.donation_attack_victim_kept
  Dreggference.Evm.naive_share_price_inflation_takes_deposit
  Dreggference.Evm.EvmProg.compile_size_le
  Dreggference.Evm.dreggFiYieldAdapter_refine
  Dreggference.Evm.dreggFiYieldAdapter_refine_entered
  Dreggference.Evm.dreggFiYieldAdapter_refine_exit
  Dreggference.Evm.yGuardedWith_reverts_on_reentrancy
  Dreggference.Evm.yDeposit_reverts_on_reentrancy
  Dreggference.Evm.yWithdraw_reverts_on_reentrancy
  Dreggference.Evm.yRedeem_reverts_on_reentrancy
  Dreggference.Evm.yConvert_reverts_on_reentrancy
