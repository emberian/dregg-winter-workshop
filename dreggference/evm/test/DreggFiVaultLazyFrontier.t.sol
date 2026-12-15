// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

import {DreggFiTypes, IDreggFiVault} from "../src/DreggFiTypes.sol";
import {DreggFiLeanFixture} from "./DreggFiTestHelpers.sol";

/// @notice Cheatcodes beyond the shared `Vm` interface.
interface VmTree {
    function store(address target, bytes32 slot, bytes32 value) external;
    function load(address target, bytes32 slot) external view returns (bytes32);
    function cool(address target) external;
    function warp(uint256 newTimestamp) external;
    function expectRevert(bytes4 revertData) external;
}

/// @notice Depth-16 lazy frontier of the Lean-emitted `DreggFiVault`: every committed root equals an
///         independently computed depth-16 `DRGQN5K` root of the inserted leaves, roots become
///         known only through `commitRoot()`, and a root's timestamp is written once.
contract DreggFiVaultLazyFrontierTest is DreggFiLeanFixture {
    VmTree internal constant vmt = VmTree(address(uint160(uint256(keccak256("hevm cheat code")))));

    uint256 internal constant DEPTH = 16;
    uint256 internal constant SLOT_NEXT_LEAF = 8;
    uint256 internal constant SLOT_FRONTIER = 30;

    event log_named_uint(string key, uint256 val);

    function setUp() public {
        _deployFixture();
        vm.deal(address(this), 10_000 ether);
    }

    // ---------------------------------------------------------------------------------------
    // Reference roots (no frontier: level-by-level, and top-down over a uniform tree)
    // ---------------------------------------------------------------------------------------

    function _zeros() internal pure returns (bytes32[17] memory z) {
        for (uint256 l = 1; l <= DEPTH; l++) {
            z[l] = DreggFiTypes.quadNodeHash(z[l - 1], z[l - 1], z[l - 1], z[l - 1]);
        }
    }

    /// @dev Root of `leaves` padded with empty leaves to `4^16`, hashing whole levels.
    function _levelRoot(bytes32[] memory leaves) internal pure returns (bytes32) {
        bytes32[17] memory z = _zeros();
        bytes32[] memory cur = leaves;
        for (uint256 l = 0; l < DEPTH; l++) {
            uint256 m = (cur.length + 3) / 4;
            if (m == 0) return z[DEPTH];
            bytes32[] memory up = new bytes32[](m);
            for (uint256 i = 0; i < m; i++) {
                bytes32[4] memory c;
                for (uint256 j = 0; j < 4; j++) {
                    uint256 k = 4 * i + j;
                    c[j] = k < cur.length ? cur[k] : z[l];
                }
                up[i] = DreggFiTypes.quadNodeHash(c[0], c[1], c[2], c[3]);
            }
            cur = up;
        }
        return cur[0];
    }

    /// @dev Root of a level-`l` subtree whose first `count` leaves all equal `v` (`u[l]` = full subtree).
    function _uniformRoot(uint256 l, uint256 count, bytes32[17] memory u, bytes32[17] memory z)
        internal
        pure
        returns (bytes32)
    {
        if (count == 0) return z[l];
        if (count == 4 ** l) return u[l];
        uint256 sub = 4 ** (l - 1);
        bytes32[4] memory c;
        for (uint256 j = 0; j < 4; j++) {
            uint256 lo = j * sub;
            if (count >= lo + sub) c[j] = u[l - 1];
            else if (count > lo) c[j] = _uniformRoot(l - 1, count - lo, u, z);
            else c[j] = z[l - 1];
        }
        return DreggFiTypes.quadNodeHash(c[0], c[1], c[2], c[3]);
    }

    function _deposit(uint256 i) internal returns (bytes32 cm) {
        (, cm) = vault.depositEth{value: 1 + i}(bytes32(i + 1), bytes32(0), bytes24(keccak256(abi.encode(i))));
    }

    // ---------------------------------------------------------------------------------------
    // 1. Every leaf count 0..90 (all carry patterns through three levels) matches the reference
    // ---------------------------------------------------------------------------------------

    function test_CommittedRootMatchesLevelReferenceForEveryCount() public {
        bytes32[] memory leaves = new bytes32[](90);
        assertEq(vault.currentRoot(), _zeros()[DEPTH]);
        assertEq(vault.zeroHashes(DEPTH), _zeros()[DEPTH]);
        for (uint256 n = 1; n <= 90; n++) {
            leaves[n - 1] = _deposit(n - 1);
            bytes32[] memory prefix = new bytes32[](n);
            for (uint256 i = 0; i < n; i++) prefix[i] = leaves[i];
            bytes32 root = vault.commitRoot();
            assertEq(root, _levelRoot(prefix));
            assertEq(vault.currentRoot(), root);
            assertEq(vault.committedLeafCount(), n);
            assertTrue(vault.knownRoots(root));
        }
    }

    function test_ImmediateDepositPublishesSnapshotAndIncludesPendingTail() public {
        bytes32 owner = keccak256("owner");
        bytes32 tag = keccak256("tag");
        bytes24 salt = bytes24(keccak256("salt"));
        (uint32 index, bytes32 cm, bytes32 root) = vault.depositEthAndCommit{value: 1 ether}(owner, tag, salt);
        assertEq(index, 0);
        assertEq(cm, DreggFiTypes.noteCommitment(bytes32(0), 1 ether, owner, tag, salt));
        bytes32[] memory first = new bytes32[](1);
        first[0] = cm;
        assertEq(root, _levelRoot(first));
        assertEq(vault.currentRoot(), root);
        assertEq(vault.committedLeafCount(), 1);
        assertTrue(vault.knownRoots(root));

        // Cross a four-child carry and include two unrelated lazy deposits.
        bytes32[] memory all = new bytes32[](4);
        all[0] = cm;
        all[1] = _deposit(1);
        all[2] = _deposit(2);
        assertEq(vault.committedLeafCount(), 1);
        usdc.mint(address(this), 100e6);
        usdc.approve(address(vault), 100e6);
        (uint32 last, bytes32 tokenCm, bytes32 snapshot) =
            vault.depositErc20AndCommit(address(usdc), 100e6, owner, tag, salt);
        assertEq(last, 3);
        bytes32 asset = DreggFiTypes.assetFromToken(address(usdc));
        assertEq(tokenCm, DreggFiTypes.noteCommitment(asset, 100e6, owner, tag, salt));
        all[3] = tokenCm;
        assertEq(snapshot, _levelRoot(all));
        assertEq(vault.currentRoot(), snapshot);
        assertEq(vault.commitRoot(), snapshot);
        assertEq(vault.committedLeafCount(), 4);
        assertEq(vault.vaultLiability(asset), 100e6);
        assertTrue(vault.knownRoots(snapshot));
        assertTrue(vault.knownRoots(root));
    }

    function test_FailedImmediateDepositCannotPublishOtherPendingLeaves() public {
        _deposit(1);
        bytes32 oldRoot = vault.currentRoot();
        vmt.expectRevert(IDreggFiVault.ZeroAmount.selector);
        vault.depositEthAndCommit(bytes32(0), bytes32(0), bytes24(0));
        assertEq(vault.committedLeafCount(), 0);
        assertEq(vault.nextLeafIndex(), 1);
        assertEq(vault.currentRoot(), oldRoot);
    }

    /// @dev Batched commits: insert in uneven batches, commit once per batch.
    function test_BatchedCommitsMatchReference() public {
        uint256[6] memory batch = [uint256(3), 1, 12, 47, 2, 64];
        bytes32[] memory leaves = new bytes32[](129);
        uint256 n;
        for (uint256 b = 0; b < batch.length; b++) {
            for (uint256 k = 0; k < batch[b]; k++) {
                leaves[n] = _deposit(n);
                n++;
            }
            bytes32[] memory prefix = new bytes32[](n);
            for (uint256 i = 0; i < n; i++) prefix[i] = leaves[i];
            assertEq(vault.commitRoot(), _levelRoot(prefix));
        }
    }

    // ---------------------------------------------------------------------------------------
    // 2. Large counts, the 4^16 - 1 / 4^16 boundary, and `PoolFull()`
    // ---------------------------------------------------------------------------------------

    /// @dev Put the vault in the state of `n - 1` inserted leaves all equal to `v` (every frontier
    ///      position holds the full subtree root of its level), insert the `n`-th, commit, and
    ///      compare with the top-down uniform reference.
    function _checkUniformCount(uint256 n) internal {
        bytes32[17] memory z = _zeros();
        bytes32 v = DreggFiTypes.noteCommitment(bytes32(0), 1 ether, keccak256("uniform.owner"), bytes32(0), bytes24(0));
        bytes32[17] memory u;
        u[0] = v;
        for (uint256 l = 1; l <= DEPTH; l++) u[l] = DreggFiTypes.quadNodeHash(u[l - 1], u[l - 1], u[l - 1], u[l - 1]);
        for (uint256 l = 0; l < DEPTH; l++) {
            for (uint256 j = 0; j < 3; j++) {
                vmt.store(address(vault), bytes32(SLOT_FRONTIER + 3 * l + j), u[l]);
            }
        }
        vmt.store(address(vault), bytes32(SLOT_NEXT_LEAF), bytes32(n - 1));
        (uint32 idx, bytes32 cm) =
            vault.depositEth{value: 1 ether}(keccak256("uniform.owner"), bytes32(0), bytes24(0));
        assertEq(idx, n - 1);
        assertEq(cm, v);
        assertEq(vault.commitRoot(), _uniformRoot(DEPTH, n, u, z));
        assertEq(vault.committedLeafCount(), n);
    }

    function test_UniformLargeCountsMatchTopDownReference() public {
        _checkUniformCount(4 ** 8 + 1);
        _checkUniformCount(2 ** 31 + 12345);
        _checkUniformCount(4 ** 15);
        _checkUniformCount(4 ** 16 - 1);
    }

    function test_FullTreeRootAndPoolFull() public {
        _checkUniformCount(4 ** 16);
        assertEq(vault.nextLeafIndex(), 4 ** 16);
        assertEq(vault.MAX_LEAVES(), 4 ** 16);
        vmt.expectRevert(IDreggFiVault.PoolFull.selector);
        vault.depositEth{value: 1 ether}(bytes32(uint256(1)), bytes32(0), bytes24(0));
    }

    // ---------------------------------------------------------------------------------------
    // 3. Known roots, timestamps, and the spend gate
    // ---------------------------------------------------------------------------------------

    function test_RootsBecomeKnownOnlyThroughCommitAndKeepTheirTimestamp() public {
        bytes32 empty = vault.currentRoot();
        assertEq(vault.rootTimestamp(empty), 1_700_000_000);

        bytes32 cm = _deposit(0);
        bytes32[] memory one = new bytes32[](1);
        one[0] = cm;
        bytes32 expected = _levelRoot(one);
        // Inserted, not committed: the root is unchanged and the new root is unknown.
        assertEq(vault.currentRoot(), empty);
        assertFalse(vault.knownRoots(expected));
        assertEq(vault.rootTimestamp(expected), 0);
        assertEq(vault.committedLeafCount(), 0);
        assertEq(vault.nextLeafIndex(), 1);

        IDreggFiVault.SpendParams memory sp = IDreggFiVault.SpendParams({
            poolRoot: expected,
            nf0: keccak256("nf.a"),
            nf1: keccak256("nf.b"),
            cmOut: [bytes32(0), bytes32(0), bytes32(0)],
            pubAsset: DreggFiTypes.NATIVE_ASSET,
            pubOut: 1,
            recipient: RECIPIENT,
            memoHash: bytes32(0)
        });
        bytes memory proof = _makeSingleReceiptProof(SPEND_VK, vault.spendStatementsRoot(sp));
        vmt.expectRevert(IDreggFiVault.UnknownRoot.selector);
        vault.spendPrivate(sp, proof);

        vmt.warp(1_700_000_777);
        assertEq(vault.commitRoot(), expected);
        assertEq(vault.rootTimestamp(expected), 1_700_000_777);
        assertTrue(vault.knownRoots(expected));

        // A commit with nothing new returns the same root and moves no timestamp.
        vmt.warp(1_700_009_999);
        assertEq(vault.commitRoot(), expected);
        assertEq(vault.rootTimestamp(expected), 1_700_000_777);
        // The old root stays known with its own time.
        assertTrue(vault.knownRoots(empty));
        assertEq(vault.rootTimestamp(empty), 1_700_000_000);

        vault.spendPrivate(sp, proof);
        assertEq(RECIPIENT.balance, 1);
    }

    function test_CommitRootRejectsValue() public {
        (bool ok, bytes memory ret) =
            address(vault).call{value: 1}(abi.encodeWithSelector(IDreggFiVault.commitRoot.selector));
        assertFalse(ok);
        assertEq(bytes32(bytes4(ret)), bytes32(IDreggFiVault.TransferFailed.selector));
    }

    // ---------------------------------------------------------------------------------------
    // 4. Gas: deposit alone, commitRoot, deposit + commitRoot (cold = own transaction's storage)
    // ---------------------------------------------------------------------------------------

    function test_GasLazyFrontierD16() public {
        uint256 sum;
        uint256 mx;
        uint256 used;
        uint256 g;
        for (uint256 i = 0; i < 64; i++) {
            vmt.cool(address(vault));
            g = gasleft();
            _deposit(i);
            used = g - gasleft();
            sum += used;
            if (used > mx) mx = used;
            if (i == 0) emit log_named_uint("depositEth cold, leaf 0 (fresh slots)", used);
            if (i == 1) emit log_named_uint("depositEth cold, leaf 1", used);
            if (i == 3) emit log_named_uint("depositEth cold, leaf 3 (1 carry)", used);
            if (i == 15) emit log_named_uint("depositEth cold, leaf 15 (2 carries)", used);
            if (i == 63) emit log_named_uint("depositEth cold, leaf 63 (3 carries)", used);
        }
        emit log_named_uint("depositEth cold, mean of leaves 0..63", sum / 64);
        emit log_named_uint("depositEth cold, max of leaves 0..63", mx);

        g = gasleft();
        _deposit(64);
        emit log_named_uint("depositEth warm (same tx)", g - gasleft());

        vmt.cool(address(vault));
        g = gasleft();
        vault.commitRoot();
        emit log_named_uint("commitRoot cold, 65 leaves (first commit)", g - gasleft());

        vmt.cool(address(vault));
        g = gasleft();
        _deposit(65);
        vault.commitRoot();
        emit log_named_uint("depositEth + commitRoot cold, leaf 65", g - gasleft());

        vmt.cool(address(vault));
        g = gasleft();
        vault.commitRoot();
        emit log_named_uint("commitRoot cold, nothing new", g - gasleft());

        // Steady state: leaves 66..321 (frontier rows 0..3 already non-zero).
        sum = 0;
        mx = 0;
        for (uint256 i = 66; i < 322; i++) {
            vmt.cool(address(vault));
            g = gasleft();
            _deposit(i);
            used = g - gasleft();
            sum += used;
            if (used > mx) mx = used;
        }
        emit log_named_uint("depositEth cold, mean of leaves 66..321", sum / 256);
        emit log_named_uint("depositEth cold, max of leaves 66..321", mx);

        usdc.mint(address(this), 1e12);
        usdc.approve(address(vault), type(uint256).max);
        vault.depositErc20(address(usdc), 1e6, bytes32(uint256(7)), bytes32(0), bytes24(0));
        vmt.cool(address(vault));
        vmt.cool(address(usdc));
        g = gasleft();
        vault.depositErc20(address(usdc), 1e6, bytes32(uint256(8)), bytes32(0), bytes24(0));
        emit log_named_uint("depositErc20 cold", g - gasleft());
    }
}
