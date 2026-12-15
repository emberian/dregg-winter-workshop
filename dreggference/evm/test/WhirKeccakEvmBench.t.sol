// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

import {DreggFiTypes, IDreggFiVault} from "../src/DreggFiTypes.sol";
import {DreggFiLeanFixture} from "./DreggFiTestHelpers.sol";

/// @notice The Lean-emitted `WhirKeccakVerifier` (`artifacts/WhirKeccakVerifier.bin`,
///         `Dreggference.Evm.WhirKeccakVerifier`) on real `dsig-whir` `Keccak256` openings
///         (`test/fixtures/whir`, written and host-verified by `dsig-whir`'s `evm_whir_fixtures`
///         example): every schedule verifies, its gas is measured, and every tamper reverts.
///
///         Gas columns: `exec` is the execution gas of the `verifyReceipt` call; `calldata` the
///         pre-Pectra `16 * nonzero + 4 * zero` of the transaction data; `floor` the EIP-7623 floor
///         `40 * nonzero + 10 * zero`; `L1 total` is `21,000 + max(calldata + exec, floor)`. USD
///         at 0.13 gwei and $1,423/ETH.
interface WVm {
    function etch(address target, bytes calldata newRuntimeBytecode) external;
    function readFileBinary(string calldata path) external view returns (bytes memory);
    function toString(uint256 v) external pure returns (string memory);
}

interface IWhirKeccakVerifier {
    function verifyReceipt(bytes32 vkDigest, bytes32 statementsRoot, bytes calldata proof)
        external
        view
        returns (bool);
    function verifyWhirOpening(bytes32 vkDigest, bytes32 statementsRoot, bytes calldata proof)
        external
        view
        returns (bytes32);
}

contract WhirKeccakEvmBench {
    event log_string(string val);
    event log_named_uint(string key, uint256 val);
    event log_named_decimal_uint(string key, uint256 val, uint256 decimals);

    WVm internal constant vm = WVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    /// `WhirKeccakVerifier` (the `2^16`-variable Johnson106/128 schedules, transparent and
    /// zero-knowledge) and `WhirKeccakVerifierWide` (the comparison schedules).
    address internal constant VERIFIER = address(0x5748495245564d);
    address internal constant WIDE = address(0x57484952455657);

    error Check(string what);

    /// `meta.bin` field indices (`META_FIELDS` of the exporter).
    uint256 internal constant F_NUM_VARS = 0;
    uint256 internal constant F_PROOF_BYTES = 2;
    uint256 internal constant F_OFF_CLAIM_VALUE = 4;
    uint256 internal constant F_OFF_OOD0 = 5;
    uint256 internal constant F_OFF_SUMCHECK0 = 6;
    uint256 internal constant F_OFF_NEXT_ROOT0 = 7;
    uint256 internal constant F_OFF_FINAL0 = 8;
    uint256 internal constant F_OFF_NONCE0 = 9;
    uint256 internal constant F_OFF_LEAF0 = 10;
    uint256 internal constant F_OFF_SIBLING0 = 11;
    uint256 internal constant F_OFF_LEAF_LAST = 12;
    uint256 internal constant F_PROVE_US = 13;
    uint256 internal constant F_KECCAK_CALLS = 15;
    uint256 internal constant F_OFF_MASK_CLAIM = 18;
    uint256 internal constant F_OFF_SALT0 = 19;
    uint256 internal constant F_OFF_MASK_VALUE0 = 20;

    struct Fx {
        string name;
        address verifier;
        bool zk;
        bytes proof;
        bytes32 vk;
        bytes32 sroot;
        uint256[] f;
    }

    function setUp() public {
        vm.etch(VERIFIER, vm.readFileBinary("artifacts/WhirKeccakVerifier.bin"));
        vm.etch(WIDE, vm.readFileBinary("artifacts/WhirKeccakVerifierWide.bin"));
    }

    function _load(string memory name) internal view returns (Fx memory x) {
        x.name = name;
        x.proof = vm.readFileBinary(string.concat("test/fixtures/whir/", name, ".proof.bin"));
        (x.vk, x.sroot, x.f) =
            abi.decode(vm.readFileBinary(string.concat("test/fixtures/whir/", name, ".meta.bin")), (bytes32, bytes32, uint256[]));
        if (x.proof.length != x.f[F_PROOF_BYTES]) revert Check("fixture length");
        bytes32 h = keccak256(bytes(name));
        x.zk = x.f[F_OFF_MASK_CLAIM] != 0;
        x.verifier = h == keccak256("n16_johnson106") || h == keccak256("n16_johnson128") || h == keccak256("n16_johnson106_zk")
            || h == keccak256("n16_johnson128_zk") ? VERIFIER : WIDE;
    }

    function _call(address v, bytes32 vk, bytes32 sroot, bytes memory proof) internal returns (bool ok, uint256 gasUsed, bytes memory ret) {
        bytes memory data = abi.encodeCall(IWhirKeccakVerifier.verifyReceipt, (vk, sroot, proof));
        uint256 g0 = gasleft();
        (ok, ret) = v.call(data);
        gasUsed = g0 - gasleft();
    }

    function _accepts(address v, bytes32 vk, bytes32 sroot, bytes memory proof) internal returns (bool) {
        (bool ok,, bytes memory ret) = _call(v, vk, sroot, proof);
        return ok && ret.length == 32 && abi.decode(ret, (bool));
    }

    function _calldataGas(bytes memory data) internal pure returns (uint256 standard, uint256 floor) {
        uint256 z;
        for (uint256 i = 0; i < data.length; i++) {
            if (data[i] == 0) z++;
        }
        uint256 nz = data.length - z;
        standard = 16 * nz + 4 * z;
        floor = 40 * nz + 10 * z;
    }

    /// `usd * 100` of `gas` at 0.13 gwei and $1,423/ETH.
    function _cents(uint256 gas) internal pure returns (uint256) {
        return gas * 13e7 * 142300 / 1e18;
    }

    function _row(string memory name, uint256 perTx) internal returns (uint256 total) {
        Fx memory x = _load(name);
        (bool ok, uint256 exec, bytes memory ret) = _call(x.verifier, x.vk, x.sroot, x.proof);
        if (!ok || !abi.decode(ret, (bool))) revert Check(string.concat(name, ": honest proof rejected"));
        bytes memory data = abi.encodeCall(IWhirKeccakVerifier.verifyReceipt, (x.vk, x.sroot, x.proof));
        (uint256 cd, uint256 floor) = _calldataGas(data);
        total = 21000 + (cd + exec > floor ? cd + exec : floor);
        emit log_string(
            string.concat(
                "| ", name, " | ", vm.toString(x.f[F_NUM_VARS]), " | ", vm.toString(x.proof.length), " | ",
                vm.toString(cd), " | ", vm.toString(floor), " | ", vm.toString(exec), " | ", vm.toString(total), " | $",
                _usd(_cents(total)), " | $", _usd(_cents(total) / perTx), " (/", vm.toString(perTx), ") | ",
                vm.toString(x.f[F_PROVE_US] / 1000), " ms | ", vm.toString(x.f[F_KECCAK_CALLS]), " |"
            )
        );
    }

    function _usd(uint256 cents) internal pure returns (string memory) {
        uint256 frac = cents % 100;
        return string.concat(vm.toString(cents / 100), ".", frac < 10 ? "0" : "", vm.toString(frac));
    }

    function test_gas_table() public {
        emit log_string("| profile | n | proof B | calldata (16/4) | EIP-7623 floor (40/10) | verify exec | L1 total | USD | USD/tx | prove | keccak calls |");
        emit log_string("|---|---|---|---|---|---|---|---|---|---|---|");
        _row("n16_johnson106", 1);
        _row("n16_johnson128", 1);
        _row("n16_johnson106_zk", 1);
        _row("n16_johnson128_zk", 1);
        _row("n16_qrom128", 1);
        _row("n16_unique80", 1);
        _row("n20_johnson106", 16);
        _row("n20_johnson106", 64);
        _row("n20_johnson128", 16);
        _row("n20_johnson128", 64);
    }

    /// The opening digest is `keccak256(root || [tree_nonce] || nclaims || claims)` of the proof's
    /// statement.
    function test_opening_digest() public view {
        _digest("n16_johnson106");
        _digest("n16_johnson106_zk");
    }

    function _digest(string memory name) internal view {
        Fx memory x = _load(name);
        uint256 stmtLen = 36 + (x.zk ? 32 : 0) + 40 * (x.f[F_NUM_VARS] + 1);
        bytes memory stmt = new bytes(stmtLen);
        for (uint256 i = 0; i < stmtLen; i++) {
            stmt[i] = x.proof[i];
        }
        bytes32 got = IWhirKeccakVerifier(VERIFIER).verifyWhirOpening(x.vk, x.sroot, x.proof);
        if (got != keccak256(stmt)) revert Check("opening digest");
    }

    function _flip(bytes memory proof, uint256 at, uint8 mask) internal pure returns (bytes memory out) {
        out = bytes.concat(proof);
        out[at] = bytes1(uint8(out[at]) ^ mask);
    }

    function _mustRevert(Fx memory x, bytes memory proof, string memory what) internal {
        if (_accepts(x.verifier, x.vk, x.sroot, proof)) revert Check(string.concat(x.name, ": tamper accepted: ", what));
    }

    function _tampers(string memory name) internal {
        Fx memory x = _load(name);
        if (!_accepts(x.verifier, x.vk, x.sroot, x.proof)) revert Check(string.concat(name, ": honest proof rejected"));
        uint256[] memory f = x.f;
        // Lowest-bit flips keep every limb canonical: these reach the protocol checks.
        _mustRevert(x, _flip(x.proof, f[F_OFF_CLAIM_VALUE] + 7, 1), "claimed evaluation");
        if (f[F_OFF_OOD0] != f[F_OFF_SUMCHECK0]) _mustRevert(x, _flip(x.proof, f[F_OFF_OOD0] + 7, 1), "ood answer");
        _mustRevert(x, _flip(x.proof, f[F_OFF_SUMCHECK0] + 7, 1), "sumcheck message");
        _mustRevert(x, _flip(x.proof, f[F_OFF_NEXT_ROOT0] + 31, 1), "next root");
        _mustRevert(x, _flip(x.proof, f[F_OFF_FINAL0] + 7, 1), "final polynomial");
        _mustRevert(x, _flip(x.proof, f[F_OFF_NONCE0] + 7, 1), "pow nonce");
        _mustRevert(x, _flip(x.proof, f[F_OFF_LEAF0] + 7, 1), "round-0 leaf value");
        _mustRevert(x, _flip(x.proof, f[F_OFF_SIBLING0] + 31, 1), "merkle sibling");
        _mustRevert(x, _flip(x.proof, f[F_OFF_LEAF_LAST] + 7, 1), "last-round leaf value");
        // One bit in the middle of the proof.
        _mustRevert(x, _flip(x.proof, x.proof.length / 2, 0x10), "1-bit flip mid-proof");
        // A non-canonical limb: the top byte of a leaf value set so the limb is >= p.
        _mustRevert(x, _flip(x.proof, f[F_OFF_LEAF0], 0xe0), "non-canonical limb");
        // Root of the commitment.
        _mustRevert(x, _flip(x.proof, 31, 1), "commitment root");
        uint256 count = f[F_OFF_OOD0] != f[F_OFF_SUMCHECK0] ? 17 : 16;
        if (x.zk) {
            // Zero knowledge: the tree nonce, the mask claim `mu`, a leaf's salt and mask value.
            _mustRevert(x, _flip(x.proof, 63, 1), "tree nonce");
            _mustRevert(x, _flip(x.proof, f[F_OFF_MASK_CLAIM] + 7, 1), "mask claim");
            _mustRevert(x, _flip(x.proof, f[F_OFF_SALT0] + 31, 1), "leaf salt");
            _mustRevert(x, _flip(x.proof, f[F_OFF_MASK_VALUE0] + 7, 1), "leaf mask value");
            _mustRevert(x, _flip(x.proof, f[F_OFF_MASK_VALUE0], 0xe0), "non-canonical mask limb");
            count += 5;
        }
        // Lengths.
        bytes memory shortProof = new bytes(x.proof.length - 1);
        for (uint256 i = 0; i < shortProof.length; i++) {
            shortProof[i] = x.proof[i];
        }
        _mustRevert(x, shortProof, "truncated");
        _mustRevert(x, bytes.concat(x.proof, hex"00"), "trailing byte");
        // The statements root, the verifying key.
        if (_accepts(x.verifier, x.vk, x.sroot ^ bytes32(uint256(1)), x.proof)) revert Check(string.concat(name, ": wrong statementsRoot accepted"));
        if (_accepts(x.verifier, x.vk ^ bytes32(uint256(1)), x.sroot, x.proof)) revert Check(string.concat(name, ": wrong vk accepted"));
        emit log_named_uint(string.concat(name, " tampers reverted"), count);
    }

    function test_tampers_n16_johnson106() public {
        _tampers("n16_johnson106");
    }

    function test_tampers_n16_johnson128() public {
        _tampers("n16_johnson128");
    }

    function test_tampers_n16_johnson106_zk() public {
        _tampers("n16_johnson106_zk");
    }

    function test_tampers_n16_johnson128_zk() public {
        _tampers("n16_johnson128_zk");
    }

    function test_tampers_n16_qrom128() public {
        _tampers("n16_qrom128");
    }

    function test_tampers_n16_unique80() public {
        _tampers("n16_unique80");
    }

    function test_tampers_n20_johnson106() public {
        _tampers("n20_johnson106");
    }

    function test_tampers_n20_johnson128() public {
        _tampers("n20_johnson128");
    }

    /// A proof of one schedule under another schedule's key.
    function test_cross_schedule_rejected() public {
        Fx memory a = _load("n16_johnson106");
        Fx memory b = _load("n16_johnson128");
        if (_accepts(VERIFIER, b.vk, a.sroot, a.proof)) revert Check("johnson106 proof under the johnson128 key");
        if (_accepts(VERIFIER, a.vk, b.sroot, b.proof)) revert Check("johnson128 proof under the johnson106 key");
    }
}

/// @notice The complete shielded spend of the Lean-emitted `DreggFiVault` with
///         `WhirKeccakVerifier` as its proof verifier: deposit, then `spendPrivate`, whose receipt is
///         the zero-knowledge `n16_johnson106_zk` opening bound by Fiat–Shamir to the vault's
///         `spendStatementsRoot(sp)` (`fixtures/whir/n16_johnson106_zk_vault.*`, written by
///         `evm_whir_fixtures --only n16_johnson106_zk --sroot <root> --tag _vault`). The opening is a
///         polynomial-commitment receipt: the vault checks it is valid for its statement root; it is
///         not a proof that the spend's notes balance. Measured: the spend's execution gas
///         (verification, nullifier burns, commitment append, transfer) and its L1 total.
contract WhirKeccakVaultSpend is DreggFiLeanFixture {
    event log_string(string val);
    event log_named_bytes32(string key, bytes32 val);
    event log_named_uint(string key, uint256 val);

    error Check(string what);

    IDreggFiVault internal whirVault;
    address internal whir;
    bytes32 internal whirVk;
    bytes32 internal fixtureRoot;
    bytes internal proof;

    function setUp() public {
        _deployFixture();
        whir = _etchLean("WhirKeccakVerifier", bytes32(0));
        proof = vm.readFileBinary("test/fixtures/whir/n16_johnson106_zk_vault.proof.bin");
        (whirVk, fixtureRoot,) =
            abi.decode(vm.readFileBinary("test/fixtures/whir/n16_johnson106_zk_vault.meta.bin"), (bytes32, bytes32, uint256[]));
        bytes32 poolId = keccak256("dreggfi.evm.pool.whir.v1");
        whirVault = IDreggFiVault(_etchLean("DreggFiVault", poolId));
        whirVault.initialize(poolId, whir, address(bridge), whirVk, FILL_VK, FINALITY_GRACE);
    }

    function _spendParams() internal returns (IDreggFiVault.SpendParams memory sp, bytes32 nf0, bytes32 nf1) {
        bytes32 ownerRoot = keccak256("whir.owner.root");
        vm.prank(MAKER);
        (, bytes32 cm) = whirVault.depositEth{value: 5 ether}(ownerRoot, bytes32(0), bytes24(keccak256("whir.salt")));
        nf0 = DreggFiTypes.noteNullifier(keccak256("whir.sk"), cm, 0, whirVault.poolScope());
        nf1 = keccak256("whir.nf1");
        sp = IDreggFiVault.SpendParams({
            poolRoot: whirVault.currentRoot(),
            nf0: nf0,
            nf1: nf1,
            cmOut: [
                DreggFiTypes.noteCommitment(DreggFiTypes.NATIVE_ASSET, 3 ether, ownerRoot, bytes32(0), bytes24(keccak256("chg"))),
                bytes32(0),
                bytes32(0)
            ],
            pubAsset: DreggFiTypes.NATIVE_ASSET,
            pubOut: 2 ether,
            recipient: RECIPIENT,
            memoHash: keccak256("whir.memo")
        });
    }

    /// The statements root the fixture must be bound to (regenerate the `_vault` fixture with it
    /// when this changes).
    function test_vault_statements_root_matches_fixture() public {
        (IDreggFiVault.SpendParams memory sp,,) = _spendParams();
        bytes32 root = whirVault.spendStatementsRoot(sp);
        emit log_named_bytes32("spendStatementsRoot", root);
        if (root != fixtureRoot) revert Check("vault statements root differs from the fixture's");
    }

    function test_vault_spend_end_to_end() public {
        (IDreggFiVault.SpendParams memory sp, bytes32 nf0, bytes32 nf1) = _spendParams();
        uint256 before = RECIPIENT.balance;
        bytes memory data = abi.encodeCall(IDreggFiVault.spendPrivate, (sp, proof));
        uint256 g0 = gasleft();
        (bool ok, bytes memory ret) = address(whirVault).call(data);
        uint256 exec = g0 - gasleft();
        if (!ok) {
            assembly {
                revert(add(ret, 32), mload(ret))
            }
        }
        if (RECIPIENT.balance - before != 2 ether) revert Check("payout");
        if (!whirVault.nullifiers(nf0) || !whirVault.nullifiers(nf1)) revert Check("nullifiers");
        uint256 z;
        for (uint256 i = 0; i < data.length; i++) {
            if (data[i] == 0) z++;
        }
        uint256 cd = 16 * (data.length - z) + 4 * z;
        uint256 floor = 40 * (data.length - z) + 10 * z;
        uint256 total = 21000 + (cd + exec > floor ? cd + exec : floor);
        emit log_named_uint("vault spend calldata bytes", data.length);
        emit log_named_uint("vault spend calldata gas (16/4)", cd);
        emit log_named_uint("vault spend EIP-7623 floor (40/10)", floor);
        emit log_named_uint("vault spend exec gas (verify + burn + append + transfer)", exec);
        emit log_named_uint("vault spend L1 total", total);
        emit log_named_uint("vault spend USD cents @0.13 gwei $1423", total * 13e7 * 142300 / 1e18);
        // Spent once: the same nullifiers again revert.
        (ok,) = address(whirVault).call(data);
        if (ok) revert Check("double spend accepted");
    }

    function test_vault_spend_rejects_tampered_receipt() public {
        (IDreggFiVault.SpendParams memory sp,,) = _spendParams();
        bytes memory bad = bytes.concat(proof);
        bad[bad.length / 2] = bytes1(uint8(bad[bad.length / 2]) ^ 0x10);
        (bool ok,) = address(whirVault).call(abi.encodeCall(IDreggFiVault.spendPrivate, (sp, bad)));
        if (ok) revert Check("tampered receipt accepted");
        // The honest receipt under another spend (a different memo, so a different statements root).
        sp.memoHash = keccak256("other.memo");
        (ok,) = address(whirVault).call(abi.encodeCall(IDreggFiVault.spendPrivate, (sp, proof)));
        if (ok) revert Check("receipt accepted for another statement");
    }
}
