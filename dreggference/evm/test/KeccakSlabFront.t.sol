// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

/// @notice The constraint phases of the Lean-emitted `KeccakSlabVerifier` (`frontState`) on real
///         `SolanaKeccakSlab` proofs of format 3 (`test/fixtures`): after `STEP_INNER_FINAL` the
///         transcript state, squeeze counter, proof cursor and the hand-off values must be the Rust
///         crank verifier's (`*.kat.json`, tower basis, carried to the polynomial basis by the
///         kernels). `verifyReceipt` (both contracts) accepts each proof at its tier and refuses,
///         with the Rust's error code, a changed bit in the outer mask's hypercube sum, in a round
///         of the outer zero-check and in the mask's evaluation at the outer point.
interface FVm {
    function etch(address target, bytes calldata newRuntimeBytecode) external;
    function readFileBinary(string calldata path) external view returns (bytes memory);
    function readFile(string calldata path) external view returns (string memory);
    function parseJsonString(string calldata json, string calldata key) external pure returns (string memory);
    function parseJsonUint(string calldata json, string calldata key) external pure returns (uint256);
    function parseBytes(string calldata s) external pure returns (bytes memory);
    function toString(uint256 v) external pure returns (string memory);
    function keyExistsJson(string calldata json, string calldata key) external view returns (bool);
}

interface IFront {
    function verifyReceipt(bytes32 vkDigest, bytes32 statementsRoot, bytes calldata envelope)
        external
        view
        returns (bool);
    function initialize(address pcs) external;
    function frontState(bytes32 vkDigest, bytes32 statementsRoot, bytes calldata envelope)
        external
        view
        returns (uint256[64] memory);
}

interface IConv {
    function toPoly3(uint256 w) external view returns (uint256);
}

contract KeccakSlabFrontTest {
    FVm internal constant vm = FVm(address(uint160(uint256(keccak256("hevm cheat code")))));

    event log_named_uint(string key, uint256 val);
    event log_named_string(string key, string val);

    error Mismatch(string what, uint256 got, uint256 want);
    error WrongRevert(string what, bytes got, uint256 want);
    error SlabReject(uint256 code);

    IFront internal j128;
    IFront internal u80;
    IFront internal j106;
    IConv internal conv;

    string internal constant FX = "test/fixtures/";

    function setUp() public {
        address a = address(uint160(uint256(keccak256("keccak.slab.front.j128"))));
        vm.etch(a, vm.readFileBinary("artifacts/KeccakSlabVerifierJ128.bin"));
        j128 = IFront(a);
        address b = address(uint160(uint256(keccak256("keccak.slab.front.u80"))));
        vm.etch(b, vm.readFileBinary("artifacts/KeccakSlabVerifierU80.bin"));
        u80 = IFront(b);
        address d = address(uint160(uint256(keccak256("keccak.slab.front.j106"))));
        vm.etch(d, vm.readFileBinary("artifacts/KeccakSlabVerifierJ106.bin"));
        j106 = IFront(d);
        address c = address(uint160(uint256(keccak256("keccak.slab.front.conv"))));
        vm.etch(c, vm.readFileBinary("artifacts/KeccakSlabKernelTest.bin"));
        conv = IConv(c);
        address p = address(uint160(uint256(keccak256("keccak.slab.front.pcs"))));
        vm.etch(p, vm.readFileBinary("artifacts/KeccakSlabPcs.bin"));
        j128.initialize(p);
        u80.initialize(p);
        j106.initialize(p);
    }

    function hexFile(string memory path) internal view returns (bytes memory) {
        string memory s = vm.readFile(path);
        bytes memory raw = bytes(s);
        uint256 n = raw.length;
        while (n > 0 && (raw[n - 1] == 0x0a || raw[n - 1] == 0x0d || raw[n - 1] == 0x20)) n--;
        bytes memory t = new bytes(n + 2);
        t[0] = "0";
        t[1] = "x";
        for (uint256 i = 0; i < n; i++) t[i + 2] = raw[i];
        return vm.parseBytes(string(t));
    }

    function vkOf(string memory circuit) internal view returns (bytes memory) {
        if (keccak256(bytes(circuit)) == keccak256("smoke_and_row")) return hexFile(string.concat(FX, "smoke_and_row.vk.hex"));
        return vm.readFileBinary(string.concat(FX, circuit, ".vk.bin"));
    }

    function envelope(bytes memory vk, bytes memory proof) internal pure returns (bytes memory) {
        return abi.encodePacked(uint32(vk.length), vk, proof);
    }

    function hex32(string memory json, string memory key) internal view returns (uint256 v) {
        bytes memory b = vm.parseBytes(string.concat("0x", vm.parseJsonString(json, key)));
        for (uint256 i = 0; i < b.length && i < 32; i++) v |= uint256(uint8(b[i])) << (248 - 8 * i);
    }

    function step(string memory kat, string memory name) internal view returns (string memory key) {
        for (uint256 i = 0; i < 40; i++) {
            key = string.concat(".checkpoints[", vm.toString(i), "]");
            if (keccak256(bytes(vm.parseJsonString(kat, string.concat(key, ".after")))) == keccak256(bytes(name))) return key;
        }
        revert("no checkpoint");
    }

    function check(IFront f, string memory circuit, string memory tier) internal {
        string memory base = string.concat(FX, circuit, "_", tier);
        string memory meta = vm.readFile(string.concat(base, ".json"));
        string memory kat = vm.readFile(string.concat(base, ".kat.json"));
        bytes32 vkd = bytes32(vm.parseBytes(string.concat("0x", vm.parseJsonString(meta, ".vk_digest"))));
        bytes32 str = bytes32(vm.parseBytes(string.concat("0x", vm.parseJsonString(meta, ".statements_root"))));
        bytes memory env = envelope(vkOf(circuit), hexFile(string.concat(base, ".proof.hex")));
        uint256 g0 = gasleft();
        uint256[64] memory st = f.frontState(vkd, str, env);
        emit log_named_uint(string.concat(circuit, " ", tier, " constraint phases gas"), g0 - gasleft());
        string memory k = step(kat, "STEP_INNER_FINAL");
        uint256 trw = hex32(kat, string.concat(k, ".transcript"));
        bytes memory trb = vm.parseBytes(string.concat("0x", vm.parseJsonString(kat, string.concat(k, ".transcript"))));
        uint256 ctr = uint256(uint8(trb[32])) | (uint256(uint8(trb[33])) << 8) | (uint256(uint8(trb[34])) << 16) | (uint256(uint8(trb[35])) << 24);
        if (st[61] != trw) revert Mismatch("transcript", st[61], trw);
        if (st[62] != ctr) revert Mismatch("counter", st[62], ctr);
        uint256 cur = vm.parseJsonUint(kat, string.concat(k, ".proof_cursor"));
        if (st[63] != cur) revert Mismatch("cursor", st[63], cur);
        uint256 seg = conv.toPoly3(hex32(kat, string.concat(k, ".seg_val")));
        if (st[0] != seg) revert Mismatch("seg_val", st[0], seg);
        uint256 rhob = conv.toPoly3(hex32(kat, string.concat(k, ".rho_b")));
        if (st[1] != rhob) revert Mismatch("rho_b", st[1], rhob);
        uint256 lam = conv.toPoly3(hex32(kat, string.concat(k, ".zk_lambda")));
        if (st[3] != lam) revert Mismatch("zk_lambda", st[3], lam);
        // the outer mask's evaluation and the outer point r_j (6), r_i (row_vars), r_rb
        uint256 gOut = conv.toPoly3(hex32(kat, string.concat(k, ".zk_g_out")));
        if (st[17] != gOut) revert Mismatch("zk_g_out", st[17], gOut);
        uint256 rv = st[7];
        bytes memory rJ = vm.parseBytes(string.concat("0x", vm.parseJsonString(kat, string.concat(k, ".r_j"))));
        for (uint256 i = 0; i < 6; i++) {
            if (st[40 + i] != conv.toPoly3(word24(rJ, i))) revert Mismatch("r_j", st[40 + i], i);
        }
        bytes memory rI = vm.parseBytes(string.concat("0x", vm.parseJsonString(kat, string.concat(k, ".r_i"))));
        for (uint256 i = 0; i < rv; i++) {
            if (st[46 + i] != conv.toPoly3(word24(rI, i))) revert Mismatch("r_i", st[46 + i], i);
        }
        uint256 rRb = conv.toPoly3(hex32(kat, string.concat(k, ".r_rb")));
        if (st[46 + rv] != rRb) revert Mismatch("r_rb", st[46 + rv], rRb);
    }

    /// Element `k` (24 bytes) of a concatenated `Ext3` field, in the top of a word.
    function word24(bytes memory b, uint256 k) internal pure returns (uint256 w) {
        for (uint256 i = 0; i < 24; i++) w |= uint256(uint8(b[24 * k + i])) << (248 - 8 * i);
    }

    function startsWith(string memory s, string memory p) internal pure returns (bool) {
        bytes memory a = bytes(s);
        bytes memory b = bytes(p);
        if (a.length < b.length) return false;
        for (uint256 i = 0; i < b.length; i++) if (a[i] != b[i]) return false;
        return true;
    }

    /// `verifyReceipt` accepts the proof, and refuses each of the fixture's changed bits in the
    /// outer step's bytes with the Rust receiver's error code: one in the outer mask's hypercube
    /// sum, one in a round, one in the mask's evaluation at the outer point.
    function acceptAndRefuseOuter(IFront f, string memory circuit, string memory tier) internal {
        string memory base = string.concat(FX, circuit, "_", tier);
        string memory meta = vm.readFile(string.concat(base, ".json"));
        bytes32 vkd = bytes32(vm.parseBytes(string.concat("0x", vm.parseJsonString(meta, ".vk_digest"))));
        bytes32 str = bytes32(vm.parseBytes(string.concat("0x", vm.parseJsonString(meta, ".statements_root"))));
        bytes memory vk = vkOf(circuit);
        bytes memory proof = hexFile(string.concat(base, ".proof.hex"));
        if (uint8(proof[4]) != 3) revert Mismatch("proof format", uint8(proof[4]), 3);
        uint256 g0 = gasleft();
        bool ok = f.verifyReceipt(vkd, str, envelope(vk, proof));
        emit log_named_uint(string.concat(circuit, " ", tier, " verifyReceipt gas"), g0 - gasleft());
        if (!ok) revert Mismatch("verifyReceipt", 0, 1);
        uint256 sum;
        uint256 eval;
        uint256 round;
        for (uint256 i = 0; vm.keyExistsJson(meta, string.concat(".rejections[", vm.toString(i), "]")); i++) {
            string memory key = string.concat(".rejections[", vm.toString(i), "]");
            string memory name = vm.parseJsonString(meta, string.concat(key, ".tamper"));
            if (!startsWith(name, "bitflip_STEP_OUTER_")) continue;
            if (startsWith(name, "bitflip_STEP_OUTER_mask_sum_")) sum++;
            else if (startsWith(name, "bitflip_STEP_OUTER_mask_eval_")) eval++;
            else round++;
            uint256 off = vm.parseJsonUint(meta, string.concat(key, ".offset"));
            uint256 code = vm.parseJsonUint(meta, string.concat(key, ".err"));
            if (code != 7) revert Mismatch("the Rust's error for the outer step", code, 7);
            bytes memory bad = bytes.concat(proof);
            bad[off] = bad[off] ^ 0x01;
            (bool accepted, bytes memory ret) =
                address(f).staticcall(abi.encodeCall(IFront.verifyReceipt, (vkd, str, envelope(vk, bad))));
            if (accepted || keccak256(ret) != keccak256(abi.encodeWithSelector(SlabReject.selector, code))) {
                revert WrongRevert(name, ret, code);
            }
        }
        if (sum != 1 || eval != 1 || round != 1) revert Mismatch("outer tampers", sum + eval + round, 3);
    }

    function test_verify_and_outer_mask_smoke_u80() public {
        acceptAndRefuseOuter(u80, "smoke_and_row", "evmunique80");
    }

    function test_verify_and_outer_mask_smoke_j128() public {
        acceptAndRefuseOuter(j128, "smoke_and_row", "evmjohnson128");
    }

    function test_verify_and_outer_mask_smoke_j106() public {
        acceptAndRefuseOuter(j106, "smoke_and_row", "evmjohnson106");
    }

    function test_verify_and_outer_mask_joinsplit_d2_u80() public {
        acceptAndRefuseOuter(u80, "pool5_joinsplit_d2", "evmunique80");
    }

    function test_verify_and_outer_mask_joinsplit_d2_j128() public {
        acceptAndRefuseOuter(j128, "pool5_joinsplit_d2", "evmjohnson128");
    }

    function test_verify_and_outer_mask_joinsplit_d2_j106() public {
        acceptAndRefuseOuter(j106, "pool5_joinsplit_d2", "evmjohnson106");
    }

    /// A format-2 header is refused before anything else is read.
    function test_format_2_header_is_refused() public view {
        string memory base = string.concat(FX, "smoke_and_row_evmjohnson128");
        string memory meta = vm.readFile(string.concat(base, ".json"));
        bytes32 vkd = bytes32(vm.parseBytes(string.concat("0x", vm.parseJsonString(meta, ".vk_digest"))));
        bytes32 str = bytes32(vm.parseBytes(string.concat("0x", vm.parseJsonString(meta, ".statements_root"))));
        bytes memory bad = hexFile(string.concat(base, ".proof.hex"));
        bad[4] = 0x02;
        (bool accepted, bytes memory ret) = address(j128).staticcall(
            abi.encodeCall(IFront.verifyReceipt, (vkd, str, envelope(vkOf("smoke_and_row"), bad)))
        );
        if (accepted || keccak256(ret) != keccak256(abi.encodeWithSelector(SlabReject.selector, uint256(5)))) {
            revert WrongRevert("format 2", ret, 5);
        }
    }

    function test_front_smoke_j128() public {
        check(j128, "smoke_and_row", "evmjohnson128");
    }

    function test_front_smoke_u80() public {
        check(u80, "smoke_and_row", "evmunique80");
    }

    function test_front_smoke_j106() public {
        check(j106, "smoke_and_row", "evmjohnson106");
    }

    function test_front_joinsplit_d2_j128() public {
        check(j128, "pool5_joinsplit_d2", "evmjohnson128");
    }

    function test_front_joinsplit_d12_j128() public {
        check(j128, "pool5_joinsplit_d12", "evmjohnson128");
    }
}
