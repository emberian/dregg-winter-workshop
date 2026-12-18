// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

interface BVm {
    function etch(address target, bytes calldata newRuntimeBytecode) external;
    function readFileBinary(string calldata path) external view returns (bytes memory);
    function lastCallGas() external view returns (uint64 gasLimit, uint64 gasTotalUsed);
}

interface IOld {
    function binHashLeaf(uint256 tree, uint256 index, bytes calldata leaf) external view returns (bytes memory);
    function binHashNode(uint256 tree, uint256 level, uint256 index, bytes calldata children) external view returns (bytes memory);
    function binVerifyPath(uint256 tree, uint256 index, bytes calldata leaf, bytes calldata path, bytes calldata root)
        external view returns (bool);
    function binVerifyJsp2Tree(bytes calldata opening) external view returns (bool);
}

contract MerkleGasBefore {
    BVm constant vm = BVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    event log_named_uint(string key, uint256 val);
    IOld constant z = IOld(address(0xB171));
    IOld constant t = IOld(address(0xB170));

    function setUp() public {
        vm.etch(address(z), vm.readFileBinary("artifacts/Zku1SemVmVerifier.bin"));
        vm.etch(address(t), vm.readFileBinary("artifacts/Jsp2Tree.bin"));
    }

    function _bytes(uint256 n, uint256 seed) internal pure returns (bytes memory b) {
        b = new bytes(n);
        for (uint256 i = 0; i < n; i += 32) {
            bytes32 w = keccak256(abi.encode(seed, i));
            for (uint256 j = 0; j < 32 && i + j < n; j++) b[i + j] = w[j];
        }
    }

    function _last() internal view returns (uint256 g) {
        (, uint64 used) = vm.lastCallGas();
        g = used;
    }

    function _indices(uint256 q) internal pure returns (uint256[] memory idx) {
        idx = new uint256[](q);
        uint256 span = (1 << 17) / q;
        for (uint256 k = 0; k < q; k++) idx[k] = k * span + uint256(keccak256(abi.encode(q, k))) % span;
    }

    function _siblings(uint256[] memory idx) internal pure returns (uint256 n) {
        uint256[] memory cur = idx;
        for (uint256 level = 1; level <= 17; level++) {
            uint256[] memory next = new uint256[](cur.length);
            uint256 m = 0;
            uint256 i = 0;
            while (i < cur.length) {
                next[m++] = cur[i] >> 1;
                if (i + 1 < cur.length && cur[i + 1] == cur[i] ^ 1) i += 2;
                else { n++; i += 1; }
            }
            assembly ("memory-safe") { mstore(next, m) }
            cur = next;
        }
    }

    function _opening(uint256 q, uint256 w) internal pure returns (bytes memory o) {
        uint256[] memory idx = _indices(q);
        o = abi.encodePacked(new bytes(w), q);
        for (uint256 k = 0; k < q; k++) o = abi.encodePacked(o, idx[k], _bytes(512, 1000 + k));
        o = abi.encodePacked(o, _bytes(_siblings(idx) * w, 7));
    }

    function test_Before() public {
        z.binHashNode(3, 7, 21, _bytes(96, 1));
        emit log_named_uint("turboshake48 binHashNode", _last());
        z.binHashLeaf(0, 5, _bytes(512, 2));
        emit log_named_uint("turboshake48 binHashLeaf 512 B", _last());
        z.binVerifyPath(0, 77777, _bytes(512, 3), _bytes(17 * 48, 4), new bytes(48));
        emit log_named_uint("turboshake48 binVerifyPath height 17, 512 B leaf", _last());
        uint256[3] memory qs = [uint256(1), 16, 58];
        for (uint256 i = 0; i < 3; i++) {
            bytes memory o = _opening(qs[i], 48);
            t.binVerifyJsp2Tree(o);
            emit log_named_uint(string.concat("turboshake48 binVerifyJsp2Tree q=", i == 0 ? "1" : i == 1 ? "16" : "58"), _last());
            emit log_named_uint("  siblings", (o.length - 80 - 544 * qs[i]) / 48);
        }
        bytes memory real = vm.readFileBinary("test/fixtures/jsp2-tree.bin");
        t.binVerifyJsp2Tree(real);
        emit log_named_uint("turboshake48 binVerifyJsp2Tree real JSP2 fixture (58 q)", _last());
    }
}
