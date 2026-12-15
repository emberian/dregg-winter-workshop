// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

import {IDreggFiJoinSplitVault} from "../src/IDreggFiJoinSplitVault.sol";
import {MockERC20} from "./DreggFiTestHelpers.sol";

/// @notice Post-quantum shielded JoinSplit on Ethereum, measured: the Lean-emitted
///         `DreggFiJoinSplitVault` (`artifacts/DreggFiJoinSplitVault.bin`) against the Rust
///         `Pool5JoinSplit` statements (`test/fixtures`), and the Lean-emitted slab verifiers
///         (`KeccakSlabVerifierJ128` / `KeccakSlabVerifierU80` + their commitment contract) on real
///         proofs: execution gas of `verifyReceipt`, transaction calldata gas (pre-Pectra
///         `16 * nonzero + 4 * zero` and the EIP-7623 floor `40 * nonzero + 10 * zero`, both plus
///         `21,000`), the complete vault spend (verification, nullifier burn, two commitment
///         appends, two transfers), and USD at $1,423/ETH. Every negative case must revert.
interface BVm {
    function etch(address target, bytes calldata newRuntimeBytecode) external;
    function readFileBinary(string calldata path) external view returns (bytes memory);
    function readFile(string calldata path) external view returns (string memory);
    function exists(string calldata path) external view returns (bool);
    function parseJsonString(string calldata json, string calldata key) external pure returns (string memory);
    function parseJsonUint(string calldata json, string calldata key) external pure returns (uint256);
    function parseBytes(string calldata s) external pure returns (bytes memory);
    function toString(uint256 v) external pure returns (string memory);
    function skip(bool skipTest) external;
    function chainId(uint256 newChainId) external;
    function deal(address account, uint256 newBalance) external;
    function prank(address msgSender) external;
    function startPrank(address msgSender) external;
    function stopPrank() external;
}

interface ISlabVerifier {
    function verifyReceipt(bytes32 vkDigest, bytes32 statementsRoot, bytes calldata envelope)
        external
        view
        returns (bool);
    function initialize(address pcs) external;
}

contract EvmShieldedSlabBench {
    BVm internal constant vm = BVm(address(uint160(uint256(keccak256("hevm cheat code")))));

    event log_named_uint(string key, uint256 val);
    event log_named_string(string key, string val);
    event log_named_bytes32(string key, bytes32 val);
    event log_named_decimal_uint(string key, uint256 val, uint256 decimals);

    error Mismatch(string what, bytes32 got, bytes32 want);
    error MismatchU(string what, uint256 got, uint256 want);
    error SlabReject(uint256 code);
    error ExpectedRevert(string what);
    error WrongRevert(string what, bytes data);

    string internal constant FX = "test/fixtures/";

    /// @dev The vault fixture's `pool_scope` binds chain id 1, this address and `POOL_ID`.
    address internal constant VAULT_AT = 0x523Fd488046d39D5c5dA8614EAcE40C5064aba17;
    bytes32 internal constant POOL_ID = keccak256("dreggfi.joinsplit.pool.v1");
    address internal constant RECIPIENT = address(0xB0B);
    address internal constant RELAYER = address(0xFEE);
    address internal constant DEPOSITOR = address(0xA11CE);

    /// @dev `pool_spend::POOL_QUAD_ZERO_HASHES[1..=10]` (`dreggference-wire`).
    bytes32[10] internal ZEROS = [
        bytes32(0x3f410f43bb33b782b0012147de486ff7947ccc2ee3e45ac1524f9f9b779f7415),
        bytes32(0xd17dae7218ac36c09180efb639a1801cb5c2e6094c3a57349bc0ec3f19982069),
        bytes32(0x8b2c8449b1a54a3e33e2ca032cd3f6ef6cdf2e1bec213b68e0e401a836cab6c6),
        bytes32(0x975f9c22f9b84978371c7b0116d9bb23c23e9e669eee1f1bbc41e4c01f126a95),
        bytes32(0x91b0b2e95937e808d2b70298869ef6fb6ff0e73f9fe3974008b31ec2ec3a3b7d),
        bytes32(0xd363ee9c860a02d7c685349862ece3552140e4c70e488b6263fc6d6186c24a4d),
        bytes32(0x4a3a2802b0bf659b21535dd96729635372ad11cd2b9a7a1688fcaaaf7717d404),
        bytes32(0x8d93d5080cd157d289a7d159124ae1000dc48355b1ec60775bb294471c17c1ef),
        bytes32(0x437dba4b7abcce9035e221b199689e4b9b6daf4c332e0079876088ee723817e9),
        bytes32(0x97b94aebeb94b02b4f51db7bfe88879d7b56899181877b8046471535adaa1115)
    ];

    IDreggFiJoinSplitVault internal vault;

    // ---------------------------------------------------------------------------------------
    // Fixture plumbing
    // ---------------------------------------------------------------------------------------

    function hexFile(string memory path) internal view returns (bytes memory) {
        bytes memory raw = bytes(vm.readFile(path));
        uint256 n = raw.length;
        while (n > 0 && (raw[n - 1] == 0x0a || raw[n - 1] == 0x0d || raw[n - 1] == 0x20)) n--;
        bytes memory t = new bytes(n + 2);
        t[0] = "0";
        t[1] = "x";
        for (uint256 i = 0; i < n; i++) t[i + 2] = raw[i];
        return vm.parseBytes(string(t));
    }

    function jsonHex(string memory json, string memory key) internal pure returns (bytes memory) {
        return vm.parseBytes(string.concat("0x", vm.parseJsonString(json, key)));
    }

    function jsonB32(string memory json, string memory key) internal pure returns (bytes32) {
        return bytes32(jsonHex(json, key));
    }

    function vkPath(string memory circuit) internal pure returns (string memory) {
        if (keccak256(bytes(circuit)) == keccak256("smoke_and_row")) return string.concat(FX, "smoke_and_row.vk.hex");
        return string.concat(FX, circuit, ".vk.bin");
    }

    function vkOf(string memory circuit) internal view returns (bytes memory) {
        if (keccak256(bytes(circuit)) == keccak256("smoke_and_row")) return hexFile(vkPath(circuit));
        return vm.readFileBinary(vkPath(circuit));
    }

    function envelope(bytes memory vk, bytes memory proof) internal pure returns (bytes memory) {
        return abi.encodePacked(uint32(vk.length), vk, proof);
    }

    /// @dev Etch `KeccakSlabVerifier<T>` and its commitment contract and wire them; `address(0)`
    ///      when the artifacts are not emitted yet.
    function deployVerifier(string memory t) internal returns (address v) {
        string memory vPath = string.concat("artifacts/KeccakSlabVerifier", t, ".bin");
        string memory pPath = string.concat("artifacts/KeccakSlabPcs", t, ".bin");
        if (!vm.exists(pPath)) pPath = "artifacts/KeccakSlabPcs.bin";
        if (!vm.exists(vPath) || !vm.exists(pPath)) return address(0);
        v = address(uint160(uint256(keccak256(abi.encodePacked("dreggfi.slab.verifier", t)))));
        address p = address(uint160(uint256(keccak256(abi.encodePacked("dreggfi.slab.pcs", t)))));
        vm.etch(v, vm.readFileBinary(vPath));
        vm.etch(p, vm.readFileBinary(pPath));
        ISlabVerifier(v).initialize(p);
    }

    function deployVault(address verifier, bytes32 vkDigest) internal returns (IDreggFiJoinSplitVault v) {
        vm.chainId(1);
        vm.etch(VAULT_AT, vm.readFileBinary("artifacts/DreggFiJoinSplitVault.bin"));
        v = IDreggFiJoinSplitVault(VAULT_AT);
        v.initialize(POOL_ID, verifier, vkDigest);
    }

    /// @dev The 42 public words of a `Pool5JoinSplit` statement from `<name>.pubio.hex`
    ///      (`u16_le(42) || (u16_le(i) || u64_le(w_i))*`), as the vault's raw-root arguments.
    struct PubStmt {
        bytes32[7] b; // pool_root, pool_scope, nf0, nf1, cm_out0, cm_out1, pub_asset
        uint64 withdraw;
        uint64 fee;
        bytes32 binding;
        bytes32 poi0;
        bytes32 poi1;
    }

    function readPub(string memory base) internal view returns (PubStmt memory s) {
        bytes memory io = hexFile(string.concat(base, ".pubio.hex"));
        if (io.length != 422 || uint8(io[0]) != 42 || uint8(io[1]) != 0) revert MismatchU("pubio header", io.length, 422);
        for (uint256 i = 0; i < 42; i++) {
            uint256 at = 2 + 10 * i;
            if (uint8(io[at]) != i || uint8(io[at + 1]) != 0) revert MismatchU("pubio index", uint8(io[at]), i);
        }
        for (uint256 f = 0; f < 7; f++) s.b[f] = chunks32(io, 4 * f);
        s.withdraw = le64(io, 28);
        s.fee = le64(io, 29);
        s.binding = chunks32(io, 30);
        s.poi0 = chunks32(io, 34);
        s.poi1 = chunks32(io, 38);
    }

    /// @dev Words `w..w+3` as the 32 memory bytes they were read from.
    function chunks32(bytes memory io, uint256 w) internal pure returns (bytes32 v) {
        for (uint256 k = 0; k < 4; k++) {
            for (uint256 j = 0; j < 8; j++) {
                v |= bytes32(uint256(uint8(io[4 + 10 * (w + k) + j])) << (248 - 8 * (8 * k + j)));
            }
        }
    }

    function le64(bytes memory io, uint256 w) internal pure returns (uint64 x) {
        for (uint256 j = 0; j < 8; j++) x |= uint64(uint8(io[4 + 10 * w + j])) << uint64(8 * j);
    }

    // ---------------------------------------------------------------------------------------
    // Gas accounting
    // ---------------------------------------------------------------------------------------

    /// @dev Number of zero bytes of `data` (32 bytes per step: one flag bit per nonzero byte).
    function zeroBytes(bytes memory data) internal pure returns (uint256 zeros) {
        uint256 n = data.length;
        uint256 nonzero;
        assembly {
            let p := add(data, 32)
            let full := and(n, not(31))
            let m4 := 0x0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
            let m2 := 0x3333333333333333333333333333333333333333333333333333333333333333
            let m1 := 0x5555555555555555555555555555555555555555555555555555555555555555
            let ones := 0x0101010101010101010101010101010101010101010101010101010101010101
            for { let i := 0 } lt(i, full) { i := add(i, 32) } {
                let w := mload(add(p, i))
                w := or(w, and(shr(4, w), m4))
                w := or(w, and(shr(2, w), m2))
                w := or(w, and(shr(1, w), m1))
                nonzero := add(nonzero, shr(248, mul(and(w, ones), ones)))
            }
            for { let i := full } lt(i, n) { i := add(i, 1) } {
                if byte(0, mload(add(p, i))) { nonzero := add(nonzero, 1) }
            }
        }
        zeros = n - nonzero;
    }

    function logUsd(string memory what, uint256 gasUsed) internal {
        // cents = gas * priceWei * $1,423 * 100 / 1e18
        emit log_named_decimal_uint(string.concat(what, " USD @0.13 gwei"), gasUsed * 13e7 * 142300 / 1e18, 2);
        emit log_named_decimal_uint(string.concat(what, " USD @1 gwei"), gasUsed * 1e9 * 142300 / 1e18, 2);
        emit log_named_decimal_uint(string.concat(what, " USD @5 gwei"), gasUsed * 5e9 * 142300 / 1e18, 2);
    }

    /// @dev Log the calldata of one transaction and its total gas both ways; returns the
    ///      EIP-7623 transaction gas `21,000 + max(standard calldata + execution, floor)`.
    function logTx(string memory what, bytes memory data, uint256 execGas) internal returns (uint256 txGas) {
        uint256 z = zeroBytes(data);
        uint256 nz = data.length - z;
        uint256 std = 16 * nz + 4 * z;
        uint256 floor = 40 * nz + 10 * z;
        emit log_named_uint(string.concat(what, " calldata bytes"), data.length);
        emit log_named_uint(string.concat(what, " calldata zero bytes"), z);
        emit log_named_uint(string.concat(what, " calldata nonzero bytes"), nz);
        emit log_named_uint(string.concat(what, " execution gas"), execGas);
        emit log_named_uint(string.concat(what, " calldata gas 16nz+4z+21000"), std + 21000);
        emit log_named_uint(string.concat(what, " calldata floor 40nz+10z+21000 (EIP-7623)"), floor + 21000);
        emit log_named_uint(string.concat(what, " tx gas pre-Pectra 21000+calldata+exec"), 21000 + std + execGas);
        txGas = 21000 + (std + execGas > floor ? std + execGas : floor);
        emit log_named_uint(string.concat(what, " tx gas Pectra 21000+max(calldata+exec,floor)"), txGas);
        emit log_named_decimal_uint(string.concat(what, " tx gas / EIP-7825 cap 2^24"), txGas * 100 / (1 << 24), 2);
        logUsd(what, txGas);
    }

    function revertData(address target, bytes memory data) internal returns (bytes memory ret) {
        bool ok;
        (ok, ret) = target.call(data);
        if (ok) revert ExpectedRevert("call succeeded");
    }

    function expectSel(string memory what, address target, bytes memory data, bytes4 sel) internal {
        bytes memory ret = revertData(target, data);
        if (ret.length < 4 || bytes4(ret) != sel) revert WrongRevert(what, ret);
        emit log_named_string(string.concat("reverted: ", what), errName(ret));
    }

    function errName(bytes memory ret) internal pure returns (string memory) {
        bytes4 s = bytes4(ret);
        if (s == SlabReject.selector) {
            uint256 code;
            assembly {
                code := mload(add(ret, 36))
            }
            return string.concat("SlabReject(", vm.toString(code), ")");
        }
        if (s == IDreggFiJoinSplitVault.UnknownRoot.selector) return "UnknownRoot()";
        if (s == IDreggFiJoinSplitVault.NullifierAlreadySpent.selector) return "NullifierAlreadySpent()";
        if (s == IDreggFiJoinSplitVault.DuplicateNullifier.selector) return "DuplicateNullifier()";
        if (s == IDreggFiJoinSplitVault.ZeroNullifier.selector) return "ZeroNullifier()";
        if (s == IDreggFiJoinSplitVault.InvalidProof.selector) return "InvalidProof()";
        if (s == IDreggFiJoinSplitVault.InvalidTerms.selector) return "InvalidTerms()";
        if (s == IDreggFiJoinSplitVault.InsufficientVaultLiability.selector) return "InsufficientVaultLiability()";
        if (s == IDreggFiJoinSplitVault.TransferFailed.selector) return "TransferFailed()";
        return "other";
    }

    function copyP(IDreggFiJoinSplitVault.JoinSplitParams memory p)
        internal
        pure
        returns (IDreggFiJoinSplitVault.JoinSplitParams memory)
    {
        return abi.decode(abi.encode(p), (IDreggFiJoinSplitVault.JoinSplitParams));
    }

    function spendData(IDreggFiJoinSplitVault.JoinSplitParams memory p, bytes memory vk, bytes memory proof)
        internal
        pure
        returns (bytes memory)
    {
        uint256 envLen = 4 + vk.length + proof.length;
        return abi.encodePacked(
            IDreggFiJoinSplitVault.spendJoinSplit.selector,
            abi.encode(p),
            uint256(448),
            envLen,
            uint32(vk.length),
            vk,
            proof,
            new bytes((32 - envLen % 32) % 32)
        );
    }

    // ---------------------------------------------------------------------------------------
    // 1. The vault's hashes are the circuit's (no verifier involved)
    // ---------------------------------------------------------------------------------------

    /// The word-at-a-time zero-byte counter behind every calldata number agrees with a byte loop.
    function test_calldata_zero_counter() public pure {
        bytes memory d = new bytes(1001);
        for (uint256 i = 0; i < d.length; i++) {
            uint256 h = uint256(keccak256(abi.encode(i)));
            d[i] = h % 3 == 0 ? bytes1(0) : bytes1(uint8(h >> 8) | 1);
            if (h % 7 == 0) d[i] = bytes1(uint8(0x80));
        }
        uint256 naive;
        for (uint256 i = 0; i < d.length; i++) if (d[i] == 0) naive++;
        if (zeroBytes(d) != naive) revert MismatchU("zero bytes", zeroBytes(d), naive);
        if (zeroBytes(new bytes(77)) != 77) revert MismatchU("all zero", zeroBytes(new bytes(77)), 77);
    }

    /// One circuit hash (one Keccak-p[1600,12] permutation) through the vault's views.
    function test_hash_gas() public {
        vault = deployVault(address(0xdead), keccak256("vk"));
        vault.quadNodeHash(0, 0, 0, 0);
        uint256 g0 = gasleft();
        vault.quadNodeHash(bytes32(uint256(1)), bytes32(uint256(2)), bytes32(uint256(3)), bytes32(uint256(4)));
        emit log_named_uint("quadNodeHash call gas (one TurboSHAKE256 block)", g0 - gasleft());
        g0 = gasleft();
        vault.noteCommitment(0, 1 ether, keccak256("o"), 0, bytes24(keccak256("s")));
        emit log_named_uint("noteCommitment call gas", g0 - gasleft());
        g0 = gasleft();
        vault.joinSplitBinding(bytes32(uint256(0xB0B)), bytes32(uint256(0xFEE)), 1, 2, vault.poolScope(), 0);
        emit log_named_uint("joinSplitBinding call gas (two blocks)", g0 - gasleft());
    }

    function test_tree_zero_hashes_are_the_circuits() public {
        vault = deployVault(address(0xdead), keccak256("vk"));
        if (vault.zeroHashes(0) != bytes32(0)) revert Mismatch("zero[0]", vault.zeroHashes(0), 0);
        for (uint256 l = 1; l <= 10; l++) {
            if (vault.zeroHashes(l) != ZEROS[l - 1]) revert Mismatch("zero", vault.zeroHashes(l), ZEROS[l - 1]);
        }
        bytes32 z11 = vault.quadNodeHash(ZEROS[9], ZEROS[9], ZEROS[9], ZEROS[9]);
        bytes32 z12 = vault.quadNodeHash(z11, z11, z11, z11);
        if (vault.zeroHashes(11) != z11) revert Mismatch("zero[11]", vault.zeroHashes(11), z11);
        if (vault.currentRoot() != z12) revert Mismatch("empty root", vault.currentRoot(), z12);
        if (!vault.knownRoots(z12)) revert ExpectedRevert("empty root known");
        emit log_named_bytes32("empty depth-12 root", z12);
    }

    string[3] internal DEPTHS = ["pool5_joinsplit_d2", "pool5_joinsplit_d12", "pool5_joinsplit_d16"];
    string[4] internal TIERS = ["everyday80", "evmunique80", "evmjohnson128", "evmjohnson106"];

    /// Every `Pool5JoinSplit` fixture: the vault rebuilds the 422-byte public block from the
    /// statement fields and hashes it to the Rust `statements_root`; its relayer binding of the
    /// fixture's terms is the statement's `relayer_recipient_binding`.
    function test_statements_root_and_binding_match_every_fixture() public {
        vault = deployVault(address(0xdead), keccak256("vk"));
        uint256 n;
        for (uint256 d = 0; d < DEPTHS.length; d++) {
            for (uint256 t = 0; t < TIERS.length; t++) {
                string memory base = string.concat(FX, DEPTHS[d], "_", TIERS[t]);
                if (!vm.exists(string.concat(base, ".json"))) continue;
                PubStmt memory s = readPub(base);
                bytes32 want = jsonB32(vm.readFile(string.concat(base, ".json")), ".statements_root");
                bytes32 got = vault.joinSplitStatementsRootRaw(
                    s.b[0], s.b[1], s.b[2], s.b[3], s.b[4], s.b[5], s.b[6], s.withdraw, s.fee, s.binding, s.poi0, s.poi1
                );
                if (got != want) revert Mismatch(base, got, want);
                bytes32 bind = vault.joinSplitBinding(
                    bytes32(uint256(0xDD) * (type(uint256).max / 0xff)),
                    bytes32(uint256(0xCC) * (type(uint256).max / 0xff)),
                    s.fee,
                    s.withdraw,
                    bytes32(uint256(0xBB) * (type(uint256).max / 0xff)),
                    bytes32(uint256(0xEE) * (type(uint256).max / 0xff))
                );
                if (bind != s.binding) revert Mismatch(string.concat(base, " binding"), bind, s.binding);
                n++;
            }
        }
        if (n < 12) revert MismatchU("fixtures checked", n, 12);
        emit log_named_uint("joinsplit fixtures whose statements root the vault reproduces", n);
    }

    /// Deposits (ETH and ERC-20) through the frontier land on the root of the directly hashed
    /// depth-12 tree, and every intermediate root stays known.
    function test_deposits_build_the_circuit_tree() public {
        vault = deployVault(address(0xdead), keccak256("vk"));
        MockERC20 tok = new MockERC20("Token", "TOK", 6);
        tok.mint(DEPOSITOR, 1e12);
        vm.deal(DEPOSITOR, 100 ether);
        bytes32 owner = keccak256("owner");
        bytes32[] memory leaves = new bytes32[](6);
        bytes32[] memory roots = new bytes32[](6);
        for (uint256 i = 0; i < 6; i++) {
            bytes24 salt = bytes24(keccak256(abi.encode("salt", i)));
            uint32 idx;
            bytes32 cm;
            if (i == 4) {
                vm.startPrank(DEPOSITOR);
                tok.approve(address(vault), 777e6);
                uint256 g0 = gasleft();
                (idx, cm) = vault.depositErc20(address(tok), 777e6, owner, salt);
                emit log_named_uint("depositErc20 gas (leaf 4)", g0 - gasleft());
                vm.stopPrank();
                bytes32 want = vault.noteCommitment(bytes32(uint256(uint160(address(tok)))), 777e6, owner, 0, salt);
                if (cm != want) revert Mismatch("erc20 note", cm, want);
            } else {
                vm.prank(DEPOSITOR);
                uint256 g0 = gasleft();
                (idx, cm) = vault.depositEth{value: (i + 1) * 0.1 ether}(owner, salt);
                emit log_named_uint(string.concat("depositEth gas (leaf ", vm.toString(i), ")"), g0 - gasleft());
                bytes32 want = vault.noteCommitment(0, uint64((i + 1) * 0.1 ether), owner, 0, salt);
                if (cm != want) revert Mismatch("eth note", cm, want);
            }
            if (idx != i) revert MismatchU("leaf index", idx, i);
            leaves[i] = cm;
            roots[i] = vault.currentRoot();
        }
        bytes32[] memory level = leaves;
        for (uint256 l = 0; l < 12; l++) {
            bytes32 z = vault.zeroHashes(l);
            bytes32[] memory up = new bytes32[]((level.length + 3) / 4);
            for (uint256 j = 0; j < up.length; j++) {
                bytes32[4] memory c;
                for (uint256 k = 0; k < 4; k++) c[k] = 4 * j + k < level.length ? level[4 * j + k] : z;
                up[j] = vault.quadNodeHash(c[0], c[1], c[2], c[3]);
            }
            level = up;
        }
        if (level[0] != roots[5]) revert Mismatch("frontier root", roots[5], level[0]);
        for (uint256 i = 0; i < 6; i++) if (!vault.knownRoots(roots[i])) revert ExpectedRevert("root known");
        if (vault.vaultLiability(0) != 1.6 ether) revert MismatchU("eth liability", vault.vaultLiability(0), 1.6 ether);
        if (vault.vaultLiability(bytes32(uint256(uint160(address(tok))))) != 777e6) revert ExpectedRevert("tok liab");
        if (vault.nextLeafIndex() != 6) revert MismatchU("next leaf", vault.nextLeafIndex(), 6);
    }

    /// The guards that run before the verifier.
    function test_spend_guards_before_verification() public {
        vault = deployVault(address(0xdead), keccak256("vk"));
        vm.deal(DEPOSITOR, 10 ether);
        vm.prank(DEPOSITOR);
        vault.depositEth{value: 1 ether}(keccak256("o"), bytes24(keccak256("s")));
        IDreggFiJoinSplitVault.JoinSplitParams memory p = IDreggFiJoinSplitVault.JoinSplitParams({
            poolRoot: vault.currentRoot(),
            nf0: keccak256("nf0"),
            nf1: keccak256("nf1"),
            cmOut0: keccak256("c0"),
            cmOut1: keccak256("c1"),
            pubAsset: 0,
            publicWithdrawAmount: 0.5 ether,
            relayerFee: 0.01 ether,
            recipient: RECIPIENT,
            relayer: RELAYER,
            memoHash: 0,
            poiLinkCommit0: 0,
            poiLinkCommit1: 0
        });
        bytes memory nothing = hex"00";
        address a = address(vault);

        // A verifier with no code returns no `true`: the spend is refused.
        expectSel("no verifier code", a, spendData(p, nothing, nothing), IDreggFiJoinSplitVault.InvalidProof.selector);

        IDreggFiJoinSplitVault.JoinSplitParams memory q = copyP(p);
        q.poolRoot = bytes32(uint256(p.poolRoot) ^ 1);
        expectSel("unknown root", a, spendData(q, nothing, nothing), IDreggFiJoinSplitVault.UnknownRoot.selector);
        q = copyP(p);
        q.nf1 = q.nf0;
        expectSel("nf0 == nf1", a, spendData(q, nothing, nothing), IDreggFiJoinSplitVault.DuplicateNullifier.selector);
        q = copyP(p);
        q.nf0 = 0;
        expectSel("zero nullifier", a, spendData(q, nothing, nothing), IDreggFiJoinSplitVault.ZeroNullifier.selector);
        q = copyP(p);
        q.publicWithdrawAmount = 1 ether;
        expectSel("outflow above liability", a, spendData(q, nothing, nothing), IDreggFiJoinSplitVault.InsufficientVaultLiability.selector);
        q = copyP(p);
        q.recipient = address(0);
        expectSel("withdraw to zero address", a, spendData(q, nothing, nothing), IDreggFiJoinSplitVault.InvalidTerms.selector);
        q = copyP(p);
        q.pubAsset = bytes32(uint256(1) << 160);
        expectSel("asset above 160 bits", a, spendData(q, nothing, nothing), IDreggFiJoinSplitVault.InvalidTerms.selector);
        // A uint64 word with dirty upper bits.
        bytes memory dirty = spendData(p, nothing, nothing);
        dirty[196 + 23] = 0x01;
        expectSel("dirty uint64", a, dirty, IDreggFiJoinSplitVault.InvalidTerms.selector);
        // Envelope offset not at the end of the parameters.
        bytes memory badOff = spendData(p, nothing, nothing);
        badOff[420 + 31] = 0x00;
        expectSel("envelope offset", a, badOff, IDreggFiJoinSplitVault.InvalidTerms.selector);
        // Value attached.
        vm.deal(address(this), 1 ether);
        (bool ok,) = a.call{value: 1}(spendData(p, nothing, nothing));
        if (ok) revert ExpectedRevert("payable spend");
    }

    // ---------------------------------------------------------------------------------------
    // 2. verifyReceipt on every fixture with a verifier contract
    // ---------------------------------------------------------------------------------------

    function benchVerify(string memory circuit, string memory tier, string memory t) internal {
        address v = deployVerifier(t);
        if (v == address(0) || !vm.exists(vkPath(circuit))) {
            emit log_named_string("not run (verifier or VK artifact missing)", string.concat(circuit, " ", tier));
            vm.skip(true);
            return;
        }
        string memory base = string.concat(FX, circuit, "_", tier);
        string memory meta = vm.readFile(string.concat(base, ".json"));
        bytes memory data = abi.encodeCall(
            ISlabVerifier.verifyReceipt,
            (jsonB32(meta, ".vk_digest"), jsonB32(meta, ".statements_root"),
             envelope(vkOf(circuit), hexFile(string.concat(base, ".proof.hex"))))
        );
        uint256 g0 = gasleft();
        (bool ok, bytes memory ret) = v.call(data);
        uint256 used = g0 - gasleft();
        if (!ok) revert WrongRevert(string.concat(base, " verifyReceipt"), ret);
        if (!abi.decode(ret, (bool))) revert ExpectedRevert("verifyReceipt true");
        logTx(string.concat(circuit, " ", tier, " verifyReceipt"), data, used);
    }

    function test_verify_smoke_j128() public {
        benchVerify("smoke_and_row", "evmjohnson128", "J128");
    }

    function test_verify_smoke_u80() public {
        benchVerify("smoke_and_row", "evmunique80", "U80");
    }

    function test_verify_joinsplit_d2_j128() public {
        benchVerify("pool5_joinsplit_d2", "evmjohnson128", "J128");
    }

    function test_verify_joinsplit_d2_u80() public {
        benchVerify("pool5_joinsplit_d2", "evmunique80", "U80");
    }

    function test_verify_joinsplit_d12_j128() public {
        benchVerify("pool5_joinsplit_d12", "evmjohnson128", "J128");
    }

    function test_verify_joinsplit_d12_u80() public {
        benchVerify("pool5_joinsplit_d12", "evmunique80", "U80");
    }

    function test_verify_joinsplit_d16_j128() public {
        benchVerify("pool5_joinsplit_d16", "evmjohnson128", "J128");
    }

    function test_verify_joinsplit_d16_u80() public {
        benchVerify("pool5_joinsplit_d16", "evmunique80", "U80");
    }

    function test_verify_smoke_j106() public {
        benchVerify("smoke_and_row", "evmjohnson106", "J106");
    }

    function test_verify_joinsplit_d2_j106() public {
        benchVerify("pool5_joinsplit_d2", "evmjohnson106", "J106");
    }

    function test_verify_joinsplit_d12_j106() public {
        benchVerify("pool5_joinsplit_d12", "evmjohnson106", "J106");
    }

    function test_verify_joinsplit_d16_j106() public {
        benchVerify("pool5_joinsplit_d16", "evmjohnson106", "J106");
    }

    // ---------------------------------------------------------------------------------------
    // 3. The complete vault spend on a proof of this vault's own tree
    // ---------------------------------------------------------------------------------------

    struct Prepared {
        IDreggFiJoinSplitVault.JoinSplitParams p;
        bytes vk;
        bytes proof;
        bytes32 vkDigest;
        bytes32 stmtRoot;
        bytes32 rootAfterFirst;
        address verifier;
        uint256 deposited;
        uint256[] depositGas;
        bytes32[] leaves;
    }

    /// `vault`: the spent notes are leaves 0 and 1, the outputs land at 2 and 3 (one parent).
    /// `vault3`: someone else's note is leaf 0, the spent notes 1 and 2, the outputs land at 3 (a
    /// parent's fourth child) and 4 (the next parent).
    function vaultBase(string memory tier, string memory variant) internal pure returns (string memory) {
        return string.concat(FX, "pool5_joinsplit_d12_", tier, "_", variant);
    }

    function readParams(string memory j) internal pure returns (IDreggFiJoinSplitVault.JoinSplitParams memory) {
        return IDreggFiJoinSplitVault.JoinSplitParams({
            poolRoot: jsonB32(j, ".pool_root"),
            nf0: jsonB32(j, ".nf0"),
            nf1: jsonB32(j, ".nf1"),
            cmOut0: jsonB32(j, ".cm_out0"),
            cmOut1: jsonB32(j, ".cm_out1"),
            pubAsset: jsonB32(j, ".pub_asset"),
            publicWithdrawAmount: uint64(vm.parseJsonUint(j, ".public_withdraw_amount")),
            relayerFee: uint64(vm.parseJsonUint(j, ".relayer_fee")),
            recipient: address(uint160(uint256(jsonB32(j, ".recipient")))),
            relayer: address(uint160(uint256(jsonB32(j, ".relayer")))),
            memoHash: jsonB32(j, ".memo_hash"),
            poiLinkCommit0: jsonB32(j, ".poi_link_commit0"),
            poiLinkCommit1: jsonB32(j, ".poi_link_commit1")
        });
    }

    /// @dev Make every deposit of fixture `j` through `vault.depositEth`, checking each note
    ///      commitment against the Rust one. `flipSibling` flips one salt bit of the last deposit
    ///      (the second spent note, the first spent note's Merkle sibling).
    function depositAll(string memory j, bool flipSibling, Prepared memory r) internal {
        uint256 n = vm.parseJsonUint(j, ".deposit_count");
        r.depositGas = new uint256[](n);
        r.leaves = new bytes32[](n);
        for (uint256 i = 0; i < n; i++) {
            string memory k = string.concat(".deposits[", vm.toString(i), "]");
            uint256 amount = vm.parseJsonUint(j, string.concat(k, ".amount"));
            bytes24 salt = bytes24(jsonHex(j, string.concat(k, ".salt")));
            bool flip = flipSibling && i + 1 == n;
            if (flip) salt ^= bytes24(uint192(1));
            vm.deal(DEPOSITOR, amount);
            vm.prank(DEPOSITOR);
            uint256 g0 = gasleft();
            (uint32 idx, bytes32 cm) = vault.depositEth{value: amount}(jsonB32(j, string.concat(k, ".owner_root")), salt);
            r.depositGas[i] = g0 - gasleft();
            if (idx != i) revert MismatchU("deposit leaf", idx, i);
            if (!flip && cm != jsonB32(j, string.concat(k, ".cm"))) revert Mismatch("deposit note commitment", cm, jsonB32(j, string.concat(k, ".cm")));
            if (i == 0) r.rootAfterFirst = vault.currentRoot();
            r.leaves[i] = cm;
            r.deposited += amount;
        }
    }

    /// @dev The depth-12 root of `leaves` hashed level by level with the vault's node hash.
    function directRoot(bytes32[] memory leaves) internal view returns (bytes32) {
        bytes32[] memory level = leaves;
        for (uint256 l = 0; l < 12; l++) {
            bytes32 z = vault.zeroHashes(l);
            bytes32[] memory up = new bytes32[]((level.length + 3) / 4);
            for (uint256 x = 0; x < up.length; x++) {
                bytes32[4] memory c;
                for (uint256 k = 0; k < 4; k++) c[k] = 4 * x + k < level.length ? level[4 * x + k] : z;
                up[x] = vault.quadNodeHash(c[0], c[1], c[2], c[3]);
            }
            level = up;
        }
        return level[0];
    }

    /// @dev Deploy the vault on the real verifier and make the fixture's deposits through it;
    ///      `ok == false` (test skipped) when an artifact is missing.
    function prepare(string memory base, string memory t, bytes32 vkOverride, bool flipSibling)
        internal
        returns (bool ok, Prepared memory r)
    {
        if (!vm.exists(string.concat(base, ".json")) || !vm.exists(vkPath("pool5_joinsplit_d12"))) {
            emit log_named_string("not run (vault fixture or VK missing)", base);
            vm.skip(true);
            return (false, r);
        }
        r.verifier = deployVerifier(t);
        if (r.verifier == address(0)) {
            emit log_named_string("not run (verifier artifacts missing)", t);
            vm.skip(true);
            return (false, r);
        }
        string memory j = vm.readFile(string.concat(base, ".json"));
        r.vkDigest = jsonB32(j, ".vk_digest");
        r.stmtRoot = jsonB32(j, ".statements_root");
        vault = deployVault(r.verifier, vkOverride == bytes32(0) ? r.vkDigest : vkOverride);
        if (vault.poolScope() != jsonB32(j, ".pool_scope")) revert Mismatch("pool scope", vault.poolScope(), jsonB32(j, ".pool_scope"));
        depositAll(j, flipSibling, r);
        r.p = readParams(j);
        r.vk = vm.readFileBinary(vkPath("pool5_joinsplit_d12"));
        r.proof = hexFile(string.concat(base, ".proof.hex"));
        ok = true;
    }

    /// Without any verifier: real deposits put the vault on the proof's `pool_root` (each
    /// deposit's commitment is the Rust note's), and the statement the vault builds from the
    /// spend parameters, its own scope and the payout addresses is the proof's statement.
    function test_vault_tree_and_statement_are_the_proofs_j128() public {
        treeAndStatement(vaultBase("evmjohnson128", "vault"));
    }

    function test_vault_tree_and_statement_are_the_proofs_u80() public {
        treeAndStatement(vaultBase("evmunique80", "vault"));
    }

    function test_vault_tree_and_statement_are_the_proofs_j128_three_deposits() public {
        treeAndStatement(vaultBase("evmjohnson128", "vault3"));
    }

    function treeAndStatement(string memory base) internal {
        if (!vm.exists(string.concat(base, ".json"))) revert ExpectedRevert(string.concat("missing ", base));
        string memory j = vm.readFile(string.concat(base, ".json"));
        vault = deployVault(address(0xdead), jsonB32(j, ".vk_digest"));
        if (vault.poolScope() != jsonB32(j, ".pool_scope")) revert Mismatch("pool scope", vault.poolScope(), jsonB32(j, ".pool_scope"));
        Prepared memory r;
        depositAll(j, false, r);
        if (vault.currentRoot() != jsonB32(j, ".pool_root")) revert Mismatch("vault root", vault.currentRoot(), jsonB32(j, ".pool_root"));
        IDreggFiJoinSplitVault.JoinSplitParams memory p = readParams(j);
        if (p.recipient != RECIPIENT || p.relayer != RELAYER) revert ExpectedRevert("payout addresses");
        (bytes32 root, bytes32 bind) = vault.joinSplitStatementsRoot(p);
        if (bind != jsonB32(j, ".relayer_recipient_binding")) revert Mismatch("binding", bind, jsonB32(j, ".relayer_recipient_binding"));
        if (root != jsonB32(j, ".statements_root")) revert Mismatch("statements root", root, jsonB32(j, ".statements_root"));
        PubStmt memory s = readPub(base);
        if (s.b[0] != p.poolRoot || s.b[1] != vault.poolScope() || s.binding != bind) revert ExpectedRevert("pubio fields");
        p.recipient = address(0xBAD);
        (bytes32 root2, bytes32 bind2) = vault.joinSplitStatementsRoot(p);
        if (root2 == root || bind2 == bind) revert ExpectedRevert("recipient bound");
        emit log_named_bytes32("vault root == proof pool_root", vault.currentRoot());
    }

    function e2e(string memory tier, string memory variant, string memory t) internal {
        string memory base = vaultBase(tier, variant);
        (bool ok, Prepared memory r) = prepare(base, t, 0, false);
        if (!ok) return;
        string memory tag = string.concat("vault spend d12 ", tier, " ", variant);
        if (vault.currentRoot() != r.p.poolRoot) revert Mismatch("vault root == proof pool_root", vault.currentRoot(), r.p.poolRoot);
        (bytes32 root, bytes32 bind) = vault.joinSplitStatementsRoot(r.p);
        string memory j = vm.readFile(string.concat(base, ".json"));
        if (bind != jsonB32(j, ".relayer_recipient_binding")) revert Mismatch("binding", bind, jsonB32(j, ".relayer_recipient_binding"));
        if (root != r.stmtRoot) revert Mismatch("statements root", root, r.stmtRoot);

        // The verifier alone, on the same envelope.
        bytes memory vdata =
            abi.encodeCall(ISlabVerifier.verifyReceipt, (r.vkDigest, root, envelope(r.vk, r.proof)));
        uint256 g0 = gasleft();
        (bool vok, bytes memory vret) = r.verifier.call(vdata);
        uint256 verifyGas = g0 - gasleft();
        if (!vok) revert WrongRevert("verifyReceipt", vret);
        vdata = "";

        bytes memory data = spendData(r.p, r.vk, r.proof);
        uint256 recipBefore = r.p.recipient.balance;
        uint256 relayerBefore = r.p.relayer.balance;
        g0 = gasleft();
        (bool sok, bytes memory sret) = address(vault).call(data);
        uint256 spendGas = g0 - gasleft();
        if (!sok) revert WrongRevert("spendJoinSplit", sret);

        if (r.p.recipient.balance - recipBefore != r.p.publicWithdrawAmount) revert ExpectedRevert("recipient paid");
        if (r.p.relayer.balance - relayerBefore != r.p.relayerFee) revert ExpectedRevert("relayer paid");
        if (!vault.nullifiers(r.p.nf0) || !vault.nullifiers(r.p.nf1)) revert ExpectedRevert("nullifiers burnt");
        uint256 n = r.leaves.length;
        if (vault.nextLeafIndex() != n + 2) revert MismatchU("leaves", vault.nextLeafIndex(), n + 2);
        uint256 out = uint256(r.p.publicWithdrawAmount) + r.p.relayerFee;
        if (vault.vaultLiability(0) != r.deposited - out) revert MismatchU("liability", vault.vaultLiability(0), r.deposited - out);
        if (address(vault).balance != r.deposited - out) revert MismatchU("vault balance", address(vault).balance, r.deposited - out);
        // The new root is the directly hashed tree of the deposits and the two outputs, and known.
        bytes32[] memory all = new bytes32[](n + 2);
        for (uint256 i = 0; i < n; i++) all[i] = r.leaves[i];
        all[n] = r.p.cmOut0;
        all[n + 1] = r.p.cmOut1;
        bytes32 want = directRoot(all);
        if (vault.currentRoot() != want) revert Mismatch("root after spend", vault.currentRoot(), want);
        if (!vault.knownRoots(want)) revert ExpectedRevert("root after spend known");

        for (uint256 i = 0; i < n; i++) {
            emit log_named_uint(string.concat(tag, " depositEth gas (leaf ", vm.toString(i), ")"), r.depositGas[i]);
        }
        emit log_named_uint(string.concat(tag, " verifyReceipt execution gas"), verifyGas);
        emit log_named_uint(string.concat(tag, " vault spend execution gas"), spendGas);
        emit log_named_uint(string.concat(tag, " vault overhead (spend - verify)"), spendGas - verifyGas);
        emit log_named_uint(string.concat(tag, " envelope bytes"), 4 + r.vk.length + r.proof.length);
        logTx(tag, data, spendGas);

        // Replay of the spent nullifiers.
        expectSel("replay", address(vault), data, IDreggFiJoinSplitVault.NullifierAlreadySpent.selector);
    }

    function test_vault_spend_d12_j128() public {
        e2e("evmjohnson128", "vault", "J128");
    }

    function test_vault_spend_d12_u80() public {
        e2e("evmunique80", "vault", "U80");
    }

    /// Outputs at leaves 3 and 4: the first output is its parent's fourth child.
    function test_vault_spend_d12_j128_outputs_across_parents() public {
        e2e("evmjohnson128", "vault3", "J128");
    }

    // ---------------------------------------------------------------------------------------
    // 4. Negative cases on the real verifier: each must revert
    // ---------------------------------------------------------------------------------------

    string internal constant NEG_TIER = "evmjohnson128";
    string internal constant NEG_T = "J128";

    function test_reject_proof_bit_flip() public {
        (bool ok, Prepared memory r) = prepare(vaultBase(NEG_TIER, "vault"), NEG_T, 0, false);
        if (!ok) return;
        r.proof[r.proof.length / 2] ^= 0x01;
        expectSel("proof 1-bit flip", address(vault), spendData(r.p, r.vk, r.proof), SlabReject.selector);
    }

    function test_reject_flipped_merkle_sibling() public {
        (bool ok, Prepared memory r) = prepare(vaultBase(NEG_TIER, "vault"), NEG_T, 0, true);
        if (!ok) return;
        // The tree holds a different sibling: the proof's root was never this vault's.
        expectSel("flipped sibling, proof root", address(vault), spendData(r.p, r.vk, r.proof), IDreggFiJoinSplitVault.UnknownRoot.selector);
        // Pointing the spend at the vault's actual root: the proof does not open it.
        r.p.poolRoot = vault.currentRoot();
        expectSel("flipped sibling, vault root", address(vault), spendData(r.p, r.vk, r.proof), SlabReject.selector);
    }

    function test_reject_mutated_nf0() public {
        (bool ok, Prepared memory r) = prepare(vaultBase(NEG_TIER, "vault"), NEG_T, 0, false);
        if (!ok) return;
        r.p.nf0 = bytes32(uint256(r.p.nf0) ^ 1);
        expectSel("nf0 mutated", address(vault), spendData(r.p, r.vk, r.proof), SlabReject.selector);
    }

    function test_reject_mutated_withdraw_amount() public {
        (bool ok, Prepared memory r) = prepare(vaultBase(NEG_TIER, "vault"), NEG_T, 0, false);
        if (!ok) return;
        r.p.publicWithdrawAmount += 1;
        expectSel("withdraw + 1", address(vault), spendData(r.p, r.vk, r.proof), SlabReject.selector);
    }

    function test_reject_swapped_recipient() public {
        (bool ok, Prepared memory r) = prepare(vaultBase(NEG_TIER, "vault"), NEG_T, 0, false);
        if (!ok) return;
        r.p.recipient = address(0xBAD);
        expectSel("recipient swapped", address(vault), spendData(r.p, r.vk, r.proof), SlabReject.selector);
    }

    function test_reject_wrong_pool_root() public {
        (bool ok, Prepared memory r) = prepare(vaultBase(NEG_TIER, "vault"), NEG_T, 0, false);
        if (!ok) return;
        IDreggFiJoinSplitVault.JoinSplitParams memory q = copyP(r.p);
        q.poolRoot = bytes32(uint256(r.p.poolRoot) ^ 1);
        expectSel("pool root not a vault root", address(vault), spendData(q, r.vk, r.proof), IDreggFiJoinSplitVault.UnknownRoot.selector);
        // A root the vault did have (after the first deposit), but not the proof's.
        q.poolRoot = r.rootAfterFirst;
        expectSel("earlier vault root", address(vault), spendData(q, r.vk, r.proof), SlabReject.selector);
    }

    function test_reject_wrong_vk_digest() public {
        (bool ok, Prepared memory r) = prepare(vaultBase(NEG_TIER, "vault"), NEG_T, keccak256("another verifying key"), false);
        if (!ok) return;
        expectSel("vault pinned another vk digest", address(vault), spendData(r.p, r.vk, r.proof), SlabReject.selector);
    }

    function test_reject_envelope_over_cap() public {
        (bool ok, Prepared memory r) = prepare(vaultBase(NEG_TIER, "vault"), NEG_T, 0, false);
        if (!ok) return;
        uint256 cap = vault.MAX_ENVELOPE_BYTES();
        // Exactly at the cap the envelope is forwarded (and the verifier refuses the padding).
        bytes memory pad = new bytes(cap - 4 - r.vk.length);
        expectSel("envelope at cap", address(vault), spendData(r.p, r.vk, pad), SlabReject.selector);
        pad = new bytes(cap + 1 - 4 - r.vk.length);
        expectSel("envelope over cap", address(vault), spendData(r.p, r.vk, pad), IDreggFiJoinSplitVault.InvalidProof.selector);
    }
}
