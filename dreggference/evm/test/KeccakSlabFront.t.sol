// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

/// @notice The constraint phases of the Lean-emitted `KeccakSlabVerifier` (`frontState`) on real
///         `SolanaKeccakSlab` proofs (`test/fixtures`): after `STEP_INNER_FINAL` the transcript
///         state, squeeze counter, proof cursor and the hand-off values must be the Rust crank
///         verifier's (`*.kat.json`, tower basis, carried to the polynomial basis by the kernels).
interface FVm {
    function etch(address target, bytes calldata newRuntimeBytecode) external;
    function readFileBinary(string calldata path) external view returns (bytes memory);
    function readFile(string calldata path) external view returns (string memory);
    function parseJsonString(string calldata json, string calldata key) external pure returns (string memory);
    function parseJsonUint(string calldata json, string calldata key) external pure returns (uint256);
    function parseBytes(string calldata s) external pure returns (bytes memory);
    function toString(uint256 v) external pure returns (string memory);
}

interface IFront {
    function frontState(bytes32 vkDigest, bytes32 statementsRoot, bytes calldata envelope)
        external
        view
        returns (uint256[43] memory);
}

interface IConv {
    function toPoly3(uint256 w) external view returns (uint256);
}

contract KeccakSlabFrontTest {
    FVm internal constant vm = FVm(address(uint160(uint256(keccak256("hevm cheat code")))));

    event log_named_uint(string key, uint256 val);
    event log_named_string(string key, string val);

    error Mismatch(string what, uint256 got, uint256 want);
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
        uint256[43] memory st = f.frontState(vkd, str, env);
        emit log_named_uint(string.concat(circuit, " ", tier, " constraint phases gas"), g0 - gasleft());
        string memory k = step(kat, "STEP_INNER_FINAL");
        uint256 trw = hex32(kat, string.concat(k, ".transcript"));
        bytes memory trb = vm.parseBytes(string.concat("0x", vm.parseJsonString(kat, string.concat(k, ".transcript"))));
        uint256 ctr = uint256(uint8(trb[32])) | (uint256(uint8(trb[33])) << 8) | (uint256(uint8(trb[34])) << 16) | (uint256(uint8(trb[35])) << 24);
        if (st[40] != trw) revert Mismatch("transcript", st[40], trw);
        if (st[41] != ctr) revert Mismatch("counter", st[41], ctr);
        uint256 cur = vm.parseJsonUint(kat, string.concat(k, ".proof_cursor"));
        if (st[42] != cur) revert Mismatch("cursor", st[42], cur);
        uint256 seg = conv.toPoly3(hex32(kat, string.concat(k, ".seg_val")));
        if (st[0] != seg) revert Mismatch("seg_val", st[0], seg);
        uint256 rhob = conv.toPoly3(hex32(kat, string.concat(k, ".rho_b")));
        if (st[1] != rhob) revert Mismatch("rho_b", st[1], rhob);
        uint256 lam = conv.toPoly3(hex32(kat, string.concat(k, ".zk_lambda")));
        if (st[3] != lam) revert Mismatch("zk_lambda", st[3], lam);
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
