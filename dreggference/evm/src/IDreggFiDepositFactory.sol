// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

/// @title Counterfactual `CREATE2` deposit addresses for `DreggFiVault` (Lean-emitted
///        `artifacts/DreggFiDepositFactory.bin`).
/// @notice A deposit address is
///         `keccak256(0xff || factory || salt || sweeperInitCodeHash())[12:]` with
///         `salt = keccak256("DRGDEPFACTORY/v1" || vault || ownerRoot || appTag || salt24 || relayerFeeCap || rescuer)`
///         (packed; `relayerFeeCap` as 16 bytes). ETH and ERC-20 sent there before or after the sweeper
///         exists are swept into `vault` as the note `(asset, amount - relayerFee, ownerRoot, appTag, salt24)`.
interface IDreggFiDepositFactory {
    error RelayerFeeAboveCap();
    error UnauthorizedRescuer();
    error ZeroAmount();
    error TransferFailed();
    error InvalidTerms();
    error DeployFailed();
    error Reentrancy();
    error UnknownSelector();

    event DepositSwept(
        address indexed depositAddress,
        address indexed vault,
        bytes32 indexed cm,
        address token,
        uint128 amount,
        uint128 relayerFee,
        uint32 leafIndex
    );
    event Rescued(address indexed depositAddress, address indexed token, address indexed to, uint256 amount);

    function predictDepositAddress(
        address vault,
        bytes32 ownerRoot,
        bytes32 appTag,
        bytes24 salt24,
        uint128 relayerFeeCap,
        address rescuer
    ) external view returns (address);

    function depositSalt(
        address vault,
        bytes32 ownerRoot,
        bytes32 appTag,
        bytes24 salt24,
        uint128 relayerFeeCap,
        address rescuer
    ) external view returns (bytes32);

    function sweeperInitCodeHash() external view returns (bytes32);

    /// @notice Sweep the address's whole ETH balance: `relayerFee` to the caller, the rest to
    ///         `vault.depositEth(ownerRoot, appTag, salt24)`.
    function sweepEth(
        address vault,
        bytes32 ownerRoot,
        bytes32 appTag,
        bytes24 salt24,
        uint128 relayerFeeCap,
        address rescuer,
        uint128 relayerFee
    ) external returns (uint32 leafIndex, bytes32 cm, uint128 deposited);

    /// @notice Sweep the address's whole `token` balance (measured as the factory's balance increase):
    ///         `relayerFee` in `token` to the caller, the rest to `vault.depositErc20`.
    function sweepErc20(
        address token,
        address vault,
        bytes32 ownerRoot,
        bytes32 appTag,
        bytes24 salt24,
        uint128 relayerFeeCap,
        address rescuer,
        uint128 relayerFee
    ) external returns (uint32 leafIndex, bytes32 cm, uint128 deposited);

    /// @notice Bound rescuer only: move the address's whole ETH balance to `to`.
    function rescueEth(
        address to,
        address vault,
        bytes32 ownerRoot,
        bytes32 appTag,
        bytes24 salt24,
        uint128 relayerFeeCap,
        address rescuer
    ) external returns (uint256 amount);

    /// @notice Bound rescuer only: move the address's whole `token` balance to `to`.
    function rescueErc20(
        address token,
        address to,
        address vault,
        bytes32 ownerRoot,
        bytes32 appTag,
        bytes24 salt24,
        uint128 relayerFeeCap,
        address rescuer
    ) external returns (uint256 amount);
}
