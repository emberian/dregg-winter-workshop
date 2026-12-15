// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

import {DreggFiTypes, IDreggFiProofVerifier, IDreggFiVault} from "../src/DreggFiTypes.sol";
import {IDreggFiDepositFactory} from "../src/IDreggFiDepositFactory.sol";
import {DreggFiLeanFixture} from "./DreggFiTestHelpers.sol";

/// @notice Log recording cheatcodes.
interface VmLogs {
    struct Log {
        bytes32[] topics;
        bytes data;
        address emitter;
    }

    function recordLogs() external;
    function getRecordedLogs() external returns (Log[] memory);
}

/// @notice A depth-16 spend witness: the note preimages, leaf indices and sibling paths behind a
///         `SpendParams` statement.
library SpendWitness {
    uint256 internal constant DEPTH = 16;

    struct Input {
        bytes32 asset;
        uint128 amount;
        bytes32 appTag;
        bytes24 salt;
        uint64 leafIndex;
        bytes32[3][16] siblings;
        bool dummy;
    }

    struct Witness {
        IDreggFiVault.SpendParams p;
        bytes32 sk;
        Input[2] inputs;
    }

    function ownerRootOf(bytes32 sk) internal pure returns (bytes32) {
        return keccak256(abi.encodePacked("DRGOWN5K/TEST", sk));
    }

    /// @dev Fold `cm` at `leafIndex` up 16 levels with the three siblings of each level.
    function pathRoot(bytes32 cm, uint64 leafIndex, bytes32[3][16] memory sib) internal pure returns (bytes32 cur) {
        cur = cm;
        uint64 idx = leafIndex;
        for (uint256 l = 0; l < DEPTH; l++) {
            uint256 pos = idx & 3;
            bytes32[4] memory c;
            uint256 k;
            for (uint256 j = 0; j < 4; j++) {
                if (j == pos) c[j] = cur;
                else c[j] = sib[l][k++];
            }
            cur = DreggFiTypes.quadNodeHash(c[0], c[1], c[2], c[3]);
            idx >>= 2;
        }
    }
}

/// @notice The `spendPrivate` relation checked in the clear: the statement is the vault's own
///         `spendStatementsRoot`, every real input opens to `poolRoot` through its depth-16 path and is
///         owned by `sk`, both nullifiers are `noteNullifier(sk, cm, leafIndex, poolScope)`, a dummy
///         input carries `0`, and the real inputs sum to `pubOut` (no shielded outputs here). No zero
///         knowledge: the witness travels in the proof bytes.
contract WitnessSpendVerifier is IDreggFiProofVerifier {
    bytes32 public immutable spendVk;

    constructor(bytes32 vk) {
        spendVk = vk;
    }

    function verifyReceipt(bytes32 vkDigest, bytes32 statementsRoot, bytes calldata proof)
        external
        view
        returns (bool)
    {
        if (vkDigest != spendVk) return false;
        SpendWitness.Witness memory w = abi.decode(proof, (SpendWitness.Witness));
        IDreggFiVault vault = IDreggFiVault(msg.sender);
        if (vault.spendStatementsRoot(w.p) != statementsRoot) return false;
        bytes32 scope = vault.poolScope();
        bytes32 owner = SpendWitness.ownerRootOf(w.sk);
        bytes32[2] memory nfs = [w.p.nf0, w.p.nf1];
        uint256 sum;
        for (uint256 i = 0; i < 2; i++) {
            SpendWitness.Input memory inp = w.inputs[i];
            bytes32 cm = DreggFiTypes.noteCommitment(inp.asset, inp.amount, owner, inp.appTag, inp.salt);
            if (nfs[i] != DreggFiTypes.noteNullifier(w.sk, cm, inp.leafIndex, scope)) return false;
            if (inp.dummy) {
                if (inp.amount != 0) return false;
                continue;
            }
            if (inp.asset != w.p.pubAsset) return false;
            if (SpendWitness.pathRoot(cm, inp.leafIndex, inp.siblings) != w.p.poolRoot) return false;
            sum += inp.amount;
        }
        for (uint256 j = 0; j < 3; j++) {
            if (w.p.cmOut[j] != bytes32(0)) return false;
        }
        return sum == w.p.pubOut;
    }
}

/// @notice Everything a wallet can rebuild from its recovery secret and the vault's logs alone.
contract WalkAwayRecovery {
    uint256 internal constant DEPTH = 16;

    bytes32 internal constant NOTE_INSERTED = keccak256("NoteInserted(uint32,bytes32)");
    bytes32 internal constant SHIELDED_DEPOSIT = keccak256("ShieldedDeposit(bytes32,uint128,uint32,bytes32)");
    bytes32 internal constant ROOT_COMMITTED = keccak256("RootCommitted(uint64,bytes32,uint64)");

    struct Found {
        bytes32 asset;
        uint128 amount;
        bytes24 salt;
        uint64 leafIndex;
        bytes32 cm;
        bytes32[3][16] siblings;
    }

    struct Recovered {
        bytes32 sk;
        bytes32 ownerRoot;
        bytes32 root;
        uint64 leafCount;
        bytes32 loggedRoot;
        // A matching deposit beyond the last snapshot needs a commit before a path exists.
        uint64 pendingDeposits;
        Found[] notes;
    }

    /// @dev The wallet's key schedule: one secret, one spend key, salts by index.
    function spendKey(bytes32 secret) public pure returns (bytes32) {
        return keccak256(abi.encodePacked("wallet.sk", secret));
    }

    function saltAt(bytes32 secret, uint256 i) public pure returns (bytes24) {
        return bytes24(keccak256(abi.encodePacked("wallet.salt", secret, i)));
    }

    /// @dev Check at most saltEnd candidate salts per deposit, scanning indices [0, saltEnd).
    function recover(bytes32 secret, address vault, VmLogs.Log[] memory logs, uint256 saltEnd)
        external
        pure
        returns (Recovered memory r)
    {
        r.sk = spendKey(secret);
        r.ownerRoot = SpendWitness.ownerRootOf(r.sk);

        // 1. Leaves and the last commitment, from the vault's logs only.
        uint256 maxLeaf;
        for (uint256 i = 0; i < logs.length; i++) {
            if (logs[i].emitter != vault) continue;
            bytes32 t0 = logs[i].topics[0];
            if (t0 == NOTE_INSERTED && uint256(logs[i].topics[1]) + 1 > maxLeaf) maxLeaf = uint256(logs[i].topics[1]) + 1;
            if (t0 == ROOT_COMMITTED) {
                r.leafCount = uint64(uint256(logs[i].topics[1]));
                r.loggedRoot = logs[i].topics[2];
            }
        }
        bytes32[] memory leaves = new bytes32[](maxLeaf);
        for (uint256 i = 0; i < logs.length; i++) {
            if (logs[i].emitter == vault && logs[i].topics[0] == NOTE_INSERTED) {
                leaves[uint256(logs[i].topics[1])] = logs[i].topics[2];
            }
        }

        // 2. The committed tree, level by level (leaves past `leafCount` are not in it yet).
        bytes32[][] memory levels = new bytes32[][](DEPTH + 1);
        bytes32[17] memory z;
        for (uint256 l = 1; l <= DEPTH; l++) z[l] = DreggFiTypes.quadNodeHash(z[l - 1], z[l - 1], z[l - 1], z[l - 1]);
        levels[0] = new bytes32[](r.leafCount);
        for (uint256 i = 0; i < r.leafCount; i++) levels[0][i] = leaves[i];
        for (uint256 l = 0; l < DEPTH; l++) {
            uint256 m = (levels[l].length + 3) / 4;
            if (m == 0) m = 1;
            levels[l + 1] = new bytes32[](m);
            for (uint256 i = 0; i < m; i++) {
                bytes32[4] memory c;
                for (uint256 j = 0; j < 4; j++) {
                    uint256 k = 4 * i + j;
                    c[j] = k < levels[l].length ? levels[l][k] : z[l];
                }
                levels[l + 1][i] = DreggFiTypes.quadNodeHash(c[0], c[1], c[2], c[3]);
            }
        }
        r.root = levels[DEPTH][0];

        // 3. Our notes: deposits whose commitment opens under our owner root and a salt we derive.
        uint256 n;
        Found[] memory buf = new Found[](logs.length);
        for (uint256 i = 0; i < logs.length; i++) {
            if (logs[i].emitter != vault || logs[i].topics[0] != SHIELDED_DEPOSIT) continue;
            bytes32 asset = logs[i].topics[1];
            uint64 leafIndex = uint64(uint256(logs[i].topics[2]));
            bytes32 cm = logs[i].topics[3];
            uint128 amount = abi.decode(logs[i].data, (uint128));
            for (uint256 j = 0; j < saltEnd; j++) {
                bytes24 salt = saltAt(secret, j);
                if (DreggFiTypes.noteCommitment(asset, amount, r.ownerRoot, bytes32(0), salt) != cm) continue;
                if (leafIndex >= r.leafCount) {
                    r.pendingDeposits++;
                    break;
                }
                Found memory f;
                f.asset = asset;
                f.amount = amount;
                f.salt = salt;
                f.leafIndex = leafIndex;
                f.cm = cm;
                uint256 idx = leafIndex;
                for (uint256 l = 0; l < DEPTH; l++) {
                    uint256 base = idx & ~uint256(3);
                    uint256 k;
                    for (uint256 q = 0; q < 4; q++) {
                        if (base + q == idx) continue;
                        f.siblings[l][k++] = base + q < levels[l].length ? levels[l][base + q] : z[l];
                    }
                    idx >>= 2;
                }
                buf[n++] = f;
                break;
            }
        }
        r.notes = new Found[](n);
        for (uint256 i = 0; i < n; i++) r.notes[i] = buf[i];
    }
}

/// @notice Walk-away exit: a depositor loses every byte of local wallet state and no relayer is
///         available. From the recovery secret and the vault's on-chain logs alone, the depositor
///         rebuilds both notes (one direct ETH deposit, one ERC-20 sent by an exchange to a
///         counterfactual address and swept), their depth-16 paths, and the committed root
///         byte for byte, then withdraws every unit with `spendPrivate` sent from their own account.
contract DreggFiWalkAwayExitTest is DreggFiLeanFixture {
    VmLogs internal constant vml = VmLogs(address(uint160(uint256(keccak256("hevm cheat code")))));

    IDreggFiVault internal wvault;
    IDreggFiDepositFactory internal factory;
    WitnessSpendVerifier internal wverifier;
    WalkAwayRecovery internal recovery;

    bytes32 internal constant SECRET = keccak256("alice.recovery.secret.v1");
    address internal constant ALICE = address(0xA1);
    address internal constant ALICE_FRESH = address(0xA2);
    address internal constant EXCHANGE = address(0xE8C4);
    address internal constant RELAYER = address(0x5E1A);
    uint128 internal constant USDC_FEE_CAP = 2e6;

    event log_named_uint(string key, uint256 val);
    event log_named_bytes32(string key, bytes32 val);

    function setUp() public {
        _deployFixture();
        wverifier = new WitnessSpendVerifier(SPEND_VK);
        wvault = IDreggFiVault(_etchLean("DreggFiVault", keccak256("walkaway.vault")));
        wvault.initialize(keccak256("walkaway.pool"), address(wverifier), address(bridge), SPEND_VK, FILL_VK, FINALITY_GRACE);
        recovery = new WalkAwayRecovery();
        vm.deal(ALICE, 10 ether);
        vm.deal(address(this), 100 ether);
        usdc.mint(EXCHANGE, 1_000_000e6);
        usdc.mint(address(this), 1_000_000e6);
        usdc.approve(address(wvault), type(uint256).max);
    }

    uint256 internal noiseNonce;

    function _noise(uint256 k) internal {
        for (uint256 i = 0; i < k; i++) {
            bytes32 who = keccak256(abi.encode("noise", noiseNonce++));
            if (i % 2 == 0) wvault.depositEth{value: 0.1 ether + i}(who, bytes32(0), bytes24(who));
            else wvault.depositErc20(address(usdc), uint128(10e6 + i), who, bytes32(0), bytes24(who));
        }
    }

    function _aliceCounterfactual() internal view returns (address) {
        return factory.predictDepositAddress(
            address(wvault),
            SpendWitness.ownerRootOf(recovery.spendKey(SECRET)),
            bytes32(0),
            recovery.saltAt(SECRET, 1),
            USDC_FEE_CAP,
            ALICE
        );
    }

    /// @dev Everything before the loss: deposits by Alice (direct ETH, ERC-20 via an exchange
    ///      withdrawal to her counterfactual address), other users, a sweep by a relayer, a commit.
    function _history() internal {
        factory = IDreggFiDepositFactory(_etchLean("DreggFiDepositFactory", bytes32(0)));
        bytes32 ownerRoot = SpendWitness.ownerRootOf(recovery.spendKey(SECRET));
        bytes24 depositSalt = recovery.saltAt(SECRET, 0);
        bytes24 sweepSalt = recovery.saltAt(SECRET, 1);
        _noise(5);
        vm.prank(ALICE);
        wvault.depositEth{value: 4 ether}(ownerRoot, bytes32(0), depositSalt);
        _noise(6);
        address cf = _aliceCounterfactual();
        vm.prank(EXCHANGE);
        usdc.transfer(cf, 2_500e6);
        vm.prank(RELAYER);
        factory.sweepErc20(address(usdc), address(wvault), ownerRoot, bytes32(0), sweepSalt, USDC_FEE_CAP, ALICE, 1e6);
        _noise(9);
        vm.prank(address(0xC0FFEE));
        wvault.commitRoot();
        // Inserted after the commit: in no known root yet.
        _noise(3);
    }

    function _input(WalkAwayRecovery.Found memory f) internal pure returns (SpendWitness.Input memory inp) {
        inp.asset = f.asset;
        inp.amount = f.amount;
        inp.salt = f.salt;
        inp.leafIndex = f.leafIndex;
        inp.siblings = f.siblings;
    }

    // The vault consumes both nullifiers. Give every recovered leaf its own dummy input
    // so two independent exits of the same asset can both finish.
    function _dummy(bytes32 asset, uint64 leafIndex) internal pure returns (SpendWitness.Input memory inp) {
        inp.asset = asset;
        inp.salt = bytes24(keccak256(abi.encodePacked("wallet.dummy", asset, leafIndex)));
        inp.dummy = true;
    }

    function _spendAll(WalkAwayRecovery.Recovered memory r, WalkAwayRecovery.Found memory f, address to)
        internal
        view
        returns (IDreggFiVault.SpendParams memory p, bytes memory proof)
    {
        bytes32 scope = wvault.poolScope();
        SpendWitness.Witness memory w;
        w.sk = r.sk;
        w.inputs[0] = _input(f);
        w.inputs[1] = _dummy(f.asset, f.leafIndex);
        bytes32 dummyCm = DreggFiTypes.noteCommitment(f.asset, 0, r.ownerRoot, bytes32(0), w.inputs[1].salt);
        p = IDreggFiVault.SpendParams({
            poolRoot: r.root,
            nf0: DreggFiTypes.noteNullifier(r.sk, f.cm, f.leafIndex, scope),
            nf1: DreggFiTypes.noteNullifier(r.sk, dummyCm, 0, scope),
            cmOut: [bytes32(0), bytes32(0), bytes32(0)],
            pubAsset: f.asset,
            pubOut: f.amount,
            recipient: to,
            memoHash: keccak256("walk-away exit")
        });
        w.p = p;
        proof = abi.encode(w);
    }

    /// No more users, scheduled job, or relayer. Time alone cannot publish an EVM root.
    /// Test the recovery and settlement flow with the cleartext witness verifier above.
    function test_LoneDepositorCanDiscoverCommitAndExit() public {
        bytes32 owner = SpendWitness.ownerRootOf(recovery.spendKey(SECRET));
        bytes24 salt = recovery.saltAt(SECRET, 0);
        vml.recordLogs();
        vm.prank(ALICE);
        wvault.depositEth{value: 1 ether}(owner, bytes32(0), salt);
        VmLogs.Log[] memory deposits = vml.getRecordedLogs();

        vm.warp(block.timestamp + 30 days);
        assertEq(wvault.nextLeafIndex(), 1);
        assertEq(wvault.committedLeafCount(), 0);
        WalkAwayRecovery.Recovered memory beforeCommit = recovery.recover(SECRET, address(wvault), deposits, 8);
        assertEq(beforeCommit.pendingDeposits, 1);
        assertEq(beforeCommit.notes.length, 0);
        assertEq(recovery.recover(keccak256("other wallet"), address(wvault), deposits, 8).pendingDeposits, 0);

        vml.recordLogs();
        vm.prank(ALICE);
        bytes32 root = wvault.commitRoot();
        VmLogs.Log[] memory commits = vml.getRecordedLogs();
        VmLogs.Log[] memory logs = new VmLogs.Log[](deposits.length + commits.length);
        for (uint256 i; i < deposits.length; i++) logs[i] = deposits[i];
        for (uint256 i; i < commits.length; i++) logs[deposits.length + i] = commits[i];
        WalkAwayRecovery.Recovered memory r = recovery.recover(SECRET, address(wvault), logs, 8);
        assertEq(r.root, root);
        assertEq(r.loggedRoot, root);
        assertEq(r.pendingDeposits, 0);
        assertEq(r.notes.length, 1);
        (IDreggFiVault.SpendParams memory p, bytes memory proof) = _spendAll(r, r.notes[0], ALICE_FRESH);
        uint256 balance = ALICE_FRESH.balance;
        vm.prank(ALICE);
        wvault.spendPrivate(p, proof);
        assertEq(ALICE_FRESH.balance - balance, 1 ether);
    }

    function test_ExtendingSaltScanDiscoversAndSpendsNinthSalt() public {
        bytes32 owner = SpendWitness.ownerRootOf(recovery.spendKey(SECRET));
        bytes24 salt7 = recovery.saltAt(SECRET, 7);
        bytes24 salt8 = recovery.saltAt(SECRET, 8);
        vml.recordLogs();
        vm.startPrank(ALICE);
        wvault.depositEth{value: 1 ether}(owner, bytes32(0), salt7);
        wvault.depositEth{value: 2 ether}(owner, bytes32(0), salt8);
        bytes32 root = wvault.commitRoot();
        vm.stopPrank();
        VmLogs.Log[] memory logs = vml.getRecordedLogs();

        WalkAwayRecovery.Recovered memory r = recovery.recover(SECRET, address(wvault), logs, 8);
        assertEq(r.notes.length, 1);
        assertEq(r.notes[0].salt, salt7);
        assertEq(r.root, root);
        r = recovery.recover(SECRET, address(wvault), logs, 9);
        assertEq(r.notes.length, 2);
        assertEq(r.notes[1].salt, salt8);
        assertEq(r.root, root);
        assertEq(recovery.recover(keccak256("other wallet"), address(wvault), logs, 9).notes.length, 0);
        (IDreggFiVault.SpendParams memory p, bytes memory proof) = _spendAll(r, r.notes[1], ALICE_FRESH);
        uint256 balance = ALICE_FRESH.balance;
        vm.prank(ALICE);
        wvault.spendPrivate(p, proof);
        assertEq(ALICE_FRESH.balance - balance, 2 ether);
        assertEq(wvault.vaultLiability(bytes32(0)), 1 ether);
        (p, proof) = _spendAll(r, r.notes[0], ALICE_FRESH);
        vm.prank(ALICE);
        wvault.spendPrivate(p, proof);
        assertEq(ALICE_FRESH.balance - balance, 3 ether);
        assertEq(wvault.vaultLiability(bytes32(0)), 0);
    }

    function test_WalkAwayExitFromSecretAndLogsAlone() public {
        vml.recordLogs();
        _history();
        VmLogs.Log[] memory logs = vml.getRecordedLogs();

        // ---- Total loss of wallet state: only SECRET and `logs` cross this line. ----
        WalkAwayRecovery.Recovered memory r = recovery.recover(SECRET, address(wvault), logs, 8);

        assertEq(r.leafCount, 22);
        assertEq(r.pendingDeposits, 0); // the three uncommitted leaves belong to others
        assertEq(wvault.committedLeafCount(), 22);
        assertEq(wvault.nextLeafIndex(), 25);
        assertEq(r.root, r.loggedRoot);
        assertEq(r.root, wvault.currentRoot());
        assertTrue(wvault.knownRoots(r.root));
        emit log_named_bytes32("reconstructed depth-16 root == currentRoot()", r.root);
        assertEq(r.notes.length, 2);

        WalkAwayRecovery.Found memory eth = r.notes[0];
        WalkAwayRecovery.Found memory usd = r.notes[1];
        assertEq(eth.asset, DreggFiTypes.NATIVE_ASSET);
        assertEq(eth.amount, 4 ether);
        assertEq(eth.leafIndex, 5);
        assertEq(usd.asset, DreggFiTypes.assetFromToken(address(usdc)));
        assertEq(usd.amount, 2_499e6);
        assertEq(usd.leafIndex, 12);

        // ---- Direct, relayer-free exits from Alice's own account. ----
        uint256 ethBefore = ALICE_FRESH.balance;
        (IDreggFiVault.SpendParams memory pe, bytes memory proofE) = _spendAll(r, eth, ALICE_FRESH);
        vm.prank(ALICE);
        wvault.spendPrivate(pe, proofE);
        assertEq(ALICE_FRESH.balance - ethBefore, 4 ether);

        (IDreggFiVault.SpendParams memory pu, bytes memory proofU) = _spendAll(r, usd, ALICE_FRESH);
        vm.prank(ALICE);
        wvault.spendPrivate(pu, proofU);
        assertEq(usdc.balanceOf(ALICE_FRESH), 2_499e6);
        assertTrue(wvault.nullifiers(pe.nf0));
        assertTrue(wvault.nullifiers(pu.nf0));

        // Replays fail.
        vm.prank(ALICE);
        vm.expectRevert(IDreggFiVault.NullifierAlreadySpent.selector);
        wvault.spendPrivate(pe, proofE);
    }

    function test_WalkAwayWitnessTeeth() public {
        vml.recordLogs();
        _history();
        VmLogs.Log[] memory logs = vml.getRecordedLogs();
        // Each `recover` call returns a fresh copy (memory structs alias on assignment).
        WalkAwayRecovery.Recovered memory r = recovery.recover(SECRET, address(wvault), logs, 8);
        WalkAwayRecovery.Found memory eth = r.notes[0];

        // A path with one wrong sibling opens to another root: the relation rejects it.
        WalkAwayRecovery.Found memory bad = recovery.recover(SECRET, address(wvault), logs, 8).notes[0];
        bad.siblings[7][1] = bytes32(uint256(bad.siblings[7][1]) ^ 1);
        (IDreggFiVault.SpendParams memory pb, bytes memory proofB) = _spendAll(r, bad, ALICE_FRESH);
        vm.prank(ALICE);
        vm.expectRevert(IDreggFiVault.InvalidProof.selector);
        wvault.spendPrivate(pb, proofB);

        // Claiming more than the note holds fails.
        WalkAwayRecovery.Found memory greedy = recovery.recover(SECRET, address(wvault), logs, 8).notes[0];
        greedy.amount = eth.amount + 1;
        (IDreggFiVault.SpendParams memory pg, bytes memory proofG) = _spendAll(r, greedy, ALICE_FRESH);
        vm.prank(ALICE);
        vm.expectRevert(IDreggFiVault.InvalidProof.selector);
        wvault.spendPrivate(pg, proofG);

        // The wrong secret finds nothing.
        WalkAwayRecovery.Recovered memory none = recovery.recover(keccak256("not.alice"), address(wvault), logs, 8);
        assertEq(none.notes.length, 0);

        // A root over every inserted leaf (including the 3 after the commit) is not known yet:
        // a note there must wait for the next `commitRoot()`.
        bytes32 later = wvault.commitRoot();
        assertTrue(later != r.root);
        assertTrue(wvault.knownRoots(r.root));
        assertEq(wvault.committedLeafCount(), 25);

        // Spending against the older, still-known root keeps working after a newer commit.
        (IDreggFiVault.SpendParams memory pe, bytes memory proofE) = _spendAll(r, eth, ALICE_FRESH);
        vm.prank(ALICE);
        wvault.spendPrivate(pe, proofE);
        assertEq(ALICE_FRESH.balance, 4 ether);
    }
}
