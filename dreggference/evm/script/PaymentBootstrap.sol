// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity 0.8.30;

interface IPaymentVault {
    function initialize(bytes32, address, address, bytes32, bytes32, uint64) external;
    function poolScope() external view returns (bytes32);
    function proofVerifier() external view returns (address);
    function spendVkDigest() external view returns (bytes32);
    function spineBridge() external view returns (address);
    function coreceiptFillVkDigest() external view returns (bytes32);
}

/// Create and initialize the Lean vault in one transaction. The router was
/// linked to the predicted child address. All code links must already exist.
/// The bootstrap itself remains at the bridge address as a permanent REVERT.
contract PaymentBootstrap {
    struct Plan {
        uint256 chainId;
        address vault;
        bytes32 vaultHash;
        bytes32 poolId;
        bytes32 spendKey;
        address[11] dependencies;
        bytes32[11] hashes;
    }

    constructor(Plan memory p, bytes memory init) {
        require(block.chainid == p.chainId && (p.chainId == 31337 || p.chainId == 11155111));
        for (uint256 i; i < p.dependencies.length; ++i) {
            address target = p.dependencies[i];
            require(target.code.length != 0 && target.codehash == p.hashes[i]);
        }
        address child;
        assembly ("memory-safe") {
            child := create(0, add(init, 32), mload(init))
        }
        require(child != address(0) && child == p.vault && child.codehash == p.vaultHash);
        address router = p.dependencies[10];
        bytes32 disabled = keccak256("DreggFi/S03/no-cross-chain-fill/v1");
        IPaymentVault vault = IPaymentVault(child);
        vault.initialize(p.poolId, router, address(this), p.spendKey, disabled, 0);
        require(vault.poolScope() == keccak256(abi.encodePacked(
            "DRGPOOL5/EVM/SCOPE/v1", uint64(block.chainid), child, p.poolId
        )));
        require(vault.proofVerifier() == router && vault.spendVkDigest() == p.spendKey);
        require(vault.spineBridge() == address(this) && vault.coreceiptFillVkDigest() == disabled);
        assembly ("memory-safe") {
            mstore(0, 0x5f5ffd) // PUSH0 PUSH0 REVERT
            return(29, 3)
        }
    }
}
