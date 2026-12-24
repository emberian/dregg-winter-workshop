// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

import {QuarterQueries} from "./QuarterQueries.sol";

interface QuarterQueryVm {
    function etch(address target, bytes calldata runtime) external;
    function readFileBinary(string calldata file) external view returns (bytes memory);
}

contract QuarterQueriesTest is QuarterQueries {
    QuarterQueryVm private constant vm = QuarterQueryVm(address(uint160(uint256(keccak256("hevm cheat code")))));
    event log_named_uint(string key, uint256 value);

    function setUp() public {
        vm.etch(address(0xB171), vm.readFileBinary("artifacts/Zku1SemVmVerifier.bin"));
    }

    function fixture() private view returns (bytes memory p, bytes memory t, uint256[135] memory a) {
        p = vm.readFileBinary("test/fixtures/jsp2-proof.bin");
        t = vm.readFileBinary("test/fixtures/jsp2-tree.bin");
        bytes memory v = vm.readFileBinary("test/fixtures/binpcs/jsp2.bin");
        for (uint256 i; i < 135; ++i) {
            for (uint256 j; j < 8; ++j) {
                a[i] |= uint256(uint8(v[12152 + i * 8 + j])) << (8 * j);
            }
        }
    }

    function replay(bytes calldata p, bytes calldata t, uint256[135] memory a) external view returns (uint256) {
        uint256 start = gasleft();
        checkQueries(p, t, a);
        return start - gasleft();
    }

    function testRustPostTerminal() public {
        (bytes memory p, bytes memory t, uint256[135] memory a) = fixture();
        emit log_named_uint("Quarter grind, draws and wire comparisons", this.replay(p, t, a));
    }

    function reject(bytes memory p, bytes memory t, uint256[135] memory a) private view {
        (bool ok,) = address(this).staticcall(abi.encodeCall(this.replay, (p, t, a)));
        require(!ok, "unexpected success");
    }

    function pivots(bytes calldata t, uint256[135] memory a) external view returns (uint256) {
        uint256 start = gasleft();
        checkPivots(t, a);
        return start - gasleft();
    }

    function testRank() public {
        (, bytes memory t, uint256[135] memory a) = fixture();
        emit log_named_uint("First five columns rank", this.pivots(t, a));
        // With the first three pairs in the base field all five columns
        // lie in the same one-dimensional subspace.
        for (uint256 j = 35; j < 65; ++j) {
            a[j] = 0;
        }
        (bool ok,) = address(this).staticcall(abi.encodeCall(this.pivots, (t, a)));
        require(!ok, "rank failure accepted");
    }

    function testWireBindings() public view {
        (bytes memory p, bytes memory t, uint256[135] memory a) = fixture();
        uint256[10] memory off =
            [
            OPENING + 8, OPENING + 64, OPENING + 1712, OPENING + STAGES, OPENING + STAGES + 8, OPENING + FIBERS,
            p.length - 33, p.length - 17, p.length - 16, p.length - 8
        ];
        for (uint256 i; i < off.length; ++i) {
            p[off[i]] ^= 0x01;
            reject(p, t, a);
            p[off[i]] ^= 0x01;
        }
        uint256[5] memory treeOff = [uint256(47), 79, 111, 623, t.length - 1];
        for (uint256 i; i < treeOff.length; ++i) {
            t[treeOff[i]] ^= 0x01;
            reject(p, t, a);
            t[treeOff[i]] ^= 0x01;
        }
        a[24] ^= 1;
        reject(p, t, a);
    }
}
