// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

import {IDreggFiVault, IERC20} from "./DreggFiTypes.sol";

/// @title ABI of the Lean-emitted `DreggFiYieldAdapter` (`Dreggference.Evm.DreggFiYieldAdapter`).
/// @notice Deployed bytes are `artifacts/DreggFiYieldAdapter.bin`; no Solidity source produces them.
///         One instance serves one Aave V3 market. The adapter is an ERC-20 share token backed by its
///         `aToken` balance; a yield-bearing shielded note is a `DreggFiVault` note whose asset is the
///         adapter (`bytes32(uint256(uint160(adapter)))`).
interface IDreggFiYieldAdapter is IERC20 {
    error Reentrancy();
    error InvalidConfig();
    error TransferFailed();
    error InvalidTerms();
    error ZeroAmount();
    error ZeroShares();
    error ZeroAssets();
    error SlippageExceeded();
    error MemoMismatch();
    error UnauthorizedCaller();
    error InsufficientShares();
    error InsufficientAllowance();
    error ShareMathOverflow();
    error UnknownSelector();

    event Transfer(address indexed from, address indexed to, uint256 value);
    event Approval(address indexed owner, address indexed spender, uint256 value);
    event YieldDeposit(address indexed depositor, bytes32 indexed noteCommitment, uint256 assets, uint256 shares);
    event YieldExit(address indexed from, address indexed receiver, uint256 shares, uint256 assets);
    event YieldConvert(bytes32 indexed lockKey, uint256 mode, uint256 sold, uint256 delivered);

    function initialize(address vault, address token, address aavePool, address aToken) external;

    /// @notice Pull `amount` underlying, supply it to Aave, and shield the minted shares as a vault note.
    function depositYieldAave(uint128 amount, bytes32 ownerRoot, bytes32 appTag, bytes24 salt, uint128 minShares)
        external
        returns (uint32 leafIndex, bytes32 noteCommitment, uint128 shares);

    /// @notice Spend a shielded share note to this adapter and pay its underlying to `receiver`.
    ///         `sp.recipient` must be the adapter, `sp.pubAsset` the adapter's asset id, and
    ///         `sp.memoHash` must equal `exitMemoHash(receiver)`.
    function withdrawYieldAave(IDreggFiVault.SpendParams calldata sp, bytes calldata proof, address receiver)
        external
        returns (uint256 assets);

    /// @notice Burn publicly held shares for their underlying.
    function redeem(uint128 shares, address receiver) external returns (uint256 assets);

    /// @notice Fill a shielded order selling the underlying for shares, with this adapter as solver.
    function convertIdleToYield(IDreggFiVault.FlashFillParams calldata fp, bytes calldata proof)
        external
        returns (bytes32 lockKey, uint256 delivered);

    /// @notice Fill a shielded order selling shares for the underlying, with this adapter as solver.
    function convertYieldToIdle(IDreggFiVault.FlashFillParams calldata fp, bytes calldata proof)
        external
        returns (bytes32 lockKey, uint256 delivered);

    function onDreggFiFlashFill(
        bytes32 lockKey,
        bytes32 sellAsset,
        uint128 soldAmount,
        bytes32 buyAsset,
        uint128 minBuyRequired,
        bytes calldata solverData
    ) external;

    function allowance(address owner, address spender) external view returns (uint256);
    function totalSupply() external view returns (uint256);
    function totalAssets() external view returns (uint256);
    function asset() external view returns (address);
    function vault() external view returns (address);
    function aavePool() external view returns (address);
    function aToken() external view returns (address);
    function VIRTUAL_OFFSET() external view returns (uint256);
    function convertToShares(uint256 assets) external view returns (uint256);
    function convertToAssets(uint256 shares) external view returns (uint256);
    function exitMemoHash(address receiver) external view returns (bytes32);
}
