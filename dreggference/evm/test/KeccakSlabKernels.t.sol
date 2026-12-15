// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

/// @notice Lean-emitted kernels of the `SolanaKeccakSlab` EVM verifier (`KeccakSlabKernelTest.bin`)
///         against known answers from `dsig-solana-wire` (`tests/evm_field_kats.rs`) carried
///         through the Lean models (`artifacts/kats/keccak_slab_kernels.json`): the tower-to-
///         polynomial basis map, the `Ext3` product, and the Keccak-256 Fiat-Shamir transcript.
interface KVm {
    function etch(address target, bytes calldata newRuntimeBytecode) external;
    function readFileBinary(string calldata path) external view returns (bytes memory);
    function readFile(string calldata path) external view returns (string memory);
    function parseJsonUintArray(string calldata json, string calldata key) external pure returns (uint256[] memory);
    function parseJsonBytes(string calldata json, string calldata key) external pure returns (bytes memory);
    function parseJsonUint(string calldata json, string calldata key) external pure returns (uint256);
}

interface IKernels {
    function toPoly3(uint256 w) external view returns (uint256);
    function toPoly1(uint256 w) external view returns (uint256);
    function extMul(uint256 a, uint256 b) external view returns (uint256);
    function trKat(bytes32 init, bytes calldata data) external view returns (uint256[8] memory);
}

contract KeccakSlabKernelsTest {
    KVm internal constant vm = KVm(address(uint160(uint256(keccak256("hevm cheat code")))));

    event log_named_uint(string key, uint256 val);

    error Mismatch(string what, uint256 i, uint256 got, uint256 want);

    IKernels internal k;
    string internal kat;

    function setUp() public {
        address a = address(uint160(uint256(keccak256("keccak.slab.kernels.etch"))));
        vm.etch(a, vm.readFileBinary("artifacts/KeccakSlabKernelTest.bin"));
        k = IKernels(a);
        kat = vm.readFile("artifacts/kats/keccak_slab_kernels.json");
    }

    function test_tower_to_poly_ext3() public view {
        uint256[] memory t = vm.parseJsonUintArray(kat, ".tower");
        uint256[] memory p = vm.parseJsonUintArray(kat, ".poly");
        for (uint256 i = 0; i < t.length; i++) {
            uint256 got = k.toPoly3(t[i]);
            if (got != p[i]) revert Mismatch("toPoly3", i, got, p[i]);
        }
    }

    function test_tower_to_poly_gf64() public view {
        uint256[] memory t = vm.parseJsonUintArray(kat, ".gfTower");
        uint256[] memory p = vm.parseJsonUintArray(kat, ".gfPoly");
        for (uint256 i = 0; i < t.length; i++) {
            uint256 got = k.toPoly1(t[i]);
            if (got != p[i]) revert Mismatch("toPoly1", i, got, p[i]);
        }
    }

    function test_ext3_mul() public {
        uint256[] memory a = vm.parseJsonUintArray(kat, ".mulA");
        uint256[] memory b = vm.parseJsonUintArray(kat, ".mulB");
        uint256[] memory c = vm.parseJsonUintArray(kat, ".mulC");
        for (uint256 i = 0; i < a.length; i++) {
            uint256 got = k.extMul(a[i], b[i]);
            if (got != c[i]) revert Mismatch("extMul", i, got, c[i]);
        }
        uint256 g0 = gasleft();
        k.extMul(a[3], b[3]);
        emit log_named_uint("extMul call gas (incl. CALL overhead)", g0 - gasleft());
    }

    function test_transcript() public view {
        bytes32 init = bytes32(vm.parseJsonUint(kat, ".trInit"));
        require(init == bytes32(vm.parseJsonUint(kat, ".trInitModel")), "init state model");
        uint256[8] memory got = k.trKat(init, vm.parseJsonBytes(kat, ".trData"));
        uint256[] memory want = vm.parseJsonUintArray(kat, ".trOut");
        for (uint256 i = 0; i < 8; i++) {
            if (got[i] != want[i]) revert Mismatch("transcript", i, got[i], want[i]);
        }
    }
}
