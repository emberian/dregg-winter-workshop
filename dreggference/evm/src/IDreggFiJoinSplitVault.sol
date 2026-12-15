// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

/// @notice ABI of the Lean-emitted `DreggFiJoinSplitVault` (`artifacts/DreggFiJoinSplitVault.bin`,
///         `Dreggference.Evm.DreggFiVaultJoinSplit`): the EVM pool of the 2-in / 2-out
///         `Pool5JoinSplit` circuit. Its tree, notes and relayer binding are the circuit's
///         single-block TurboSHAKE256 hashes; a 32-byte value enters the 42-word statement as its
///         memory bytes (word `i` = little-endian `u64` of bytes `8i..8i+8`), an address as
///         `bytes32(uint256(uint160(a)))`.
interface IDreggFiJoinSplitVault {
    /// @dev Static, 13 words at calldata offset 4 of `spendJoinSplit`.
    struct JoinSplitParams {
        bytes32 poolRoot;
        bytes32 nf0;
        bytes32 nf1;
        bytes32 cmOut0;
        bytes32 cmOut1;
        bytes32 pubAsset;
        uint64 publicWithdrawAmount;
        uint64 relayerFee;
        address recipient;
        address relayer;
        bytes32 memoHash;
        bytes32 poiLinkCommit0;
        bytes32 poiLinkCommit1;
    }

    error InvalidConfig();
    error InvalidTerms();
    error InvalidProof();
    error ZeroAmount();
    error AmountOverflow();
    error UnknownRoot();
    error ZeroNullifier();
    error DuplicateNullifier();
    error NullifierAlreadySpent();
    error InsufficientVaultLiability();
    error FlashLockAlreadyOpen();
    error TransferFailed();
    error PoolFull();

    /// @dev `newRoot` is `0` for the first output of a spend: the root after both outputs is in
    ///      the second output's event.
    event NoteInserted(uint32 indexed leafIndex, bytes32 indexed cm, bytes32 newRoot);
    event JoinSplitDeposit(bytes32 indexed asset, uint32 indexed leafIndex, bytes32 indexed cm, uint64 amount);
    event JoinSplitSpend(
        bytes32 indexed nf0,
        bytes32 indexed nf1,
        bytes32 indexed asset,
        uint64 publicWithdrawAmount,
        uint64 relayerFee,
        address recipient,
        address relayer,
        bytes32 memoHash,
        uint32 firstOutLeaf,
        bytes32 statementsRoot
    );

    /// @notice Write-once: pool id, the slab verifier (`verifyReceipt(bytes32,bytes32,bytes)`), and
    ///         the JoinSplit verifying-key digest.
    function initialize(bytes32 poolId, address proofVerifier, bytes32 joinSplitVkDigest) external;

    function depositEth(bytes32 ownerRoot, bytes24 salt) external payable returns (uint32 leafIndex, bytes32 cm);

    function depositErc20(address token, uint64 amount, bytes32 ownerRoot, bytes24 salt)
        external
        returns (uint32 leafIndex, bytes32 cm);

    /// @notice `envelope = u32_be(vkLen) || vkPayload || slabProof`.
    function spendJoinSplit(JoinSplitParams calldata p, bytes calldata envelope) external;

    /// @notice The statement root `spendJoinSplit` hands the verifier for `p` (this vault's scope),
    ///         and the relayer binding it recomputed.
    function joinSplitStatementsRoot(JoinSplitParams calldata p)
        external
        view
        returns (bytes32 statementsRoot, bytes32 binding);

    function joinSplitStatementsRootRaw(
        bytes32 poolRoot,
        bytes32 poolScope,
        bytes32 nf0,
        bytes32 nf1,
        bytes32 cmOut0,
        bytes32 cmOut1,
        bytes32 pubAsset,
        uint64 publicWithdrawAmount,
        uint64 relayerFee,
        bytes32 binding,
        bytes32 poiLinkCommit0,
        bytes32 poiLinkCommit1
    ) external view returns (bytes32);

    function joinSplitBinding(
        bytes32 recipient,
        bytes32 relayer,
        uint64 relayerFee,
        uint64 publicWithdrawAmount,
        bytes32 targetScope,
        bytes32 memoHash
    ) external view returns (bytes32);

    function noteCommitment(bytes32 asset, uint64 amount, bytes32 ownerRoot, bytes32 appTag, bytes24 salt)
        external
        view
        returns (bytes32);

    function quadNodeHash(bytes32 c0, bytes32 c1, bytes32 c2, bytes32 c3) external view returns (bytes32);

    function MAX_LEAVES() external view returns (uint256);
    function MAX_ENVELOPE_BYTES() external view returns (uint256);
    function poolId() external view returns (bytes32);
    function poolScope() external view returns (bytes32);
    function proofVerifier() external view returns (address);
    function joinSplitVkDigest() external view returns (bytes32);
    function nextLeafIndex() external view returns (uint256);
    function currentRoot() external view returns (bytes32);
    function zeroHashes(uint256 level) external view returns (bytes32);
    function knownRoots(bytes32 root) external view returns (bool);
    function nullifiers(bytes32 nf) external view returns (bool);
    function vaultLiability(bytes32 asset) external view returns (uint256);
}
