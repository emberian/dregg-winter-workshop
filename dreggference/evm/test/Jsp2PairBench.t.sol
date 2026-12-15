// SPDX-License-Identifier: Apache-2.0 OR MIT
pragma solidity ^0.8.24;

import {TestBase} from "./DreggFiTestHelpers.sol";

interface VmPairGas {
    function lastCallGas() external view returns (uint64, uint64);
}

/// Cost experiment for tree zero. Same records and sibling bytes as Jsp2Tree,
/// different hash and root. No claim about a PCS instantiated with this hash.
contract PairTreeBench {
    function root(bytes calldata tree) external pure returns (bytes32 first, bytes16 last) {
        assembly ("memory-safe") {
            // Domain = 22 zero bytes || level || be64(index) || branch.
            // The digest uses all of branch 0 and the high 16 bytes of branch 1.
            function fold(buf, size, level, index, dest) {
                let addr := or(shl(72, level), shl(8, index))
                mstore(buf, addr)
                mstore(dest, index)
                mstore(add(dest, 32), keccak256(buf, size))
                mstore(buf, add(addr, 1))
                mstore(add(dest, 64), keccak256(buf, size))
            }
            let end := add(tree.offset, tree.length)
            let n := calldataload(add(tree.offset, 48))
            if or(iszero(n), gt(n, 58)) { revert(0,0) }
            let buf := mload(64)
            let rows := add(buf, 544)
            let rowEnd := add(rows, mul(n, 96))
            mstore(64, rowEnd)
            let data := add(buf, 32)
            let cd := add(tree.offset, 80)
            let prev := 0
            for { let p := rows } lt(p, rowEnd) { p := add(p, 96) } {
                let q := calldataload(cd)
                if or(lt(q, prev), shr(17, q)) { revert(0,0) }
                prev := add(q, 1)
                calldatacopy(data, add(cd, 32), 512)
                fold(buf, 544, 0, q, p)
                cd := add(cd, 544)
            }
            for { let level := 1 } lt(level, 18) { level := add(level, 1) } {
                let dest := rows
                for { let src := rows } lt(src, rowEnd) {} {
                    let q := mload(src)
                    let side := mul(48, and(q, 1))
                    mcopy(add(data, side), add(src, 32), 48)
                    src := add(src, 96)
                    let other := add(data, sub(48, side))
                    switch and(lt(src, rowEnd), eq(mload(src), xor(q, 1)))
                    case 1 {
                        mcopy(other, add(src, 32), 48)
                        src := add(src, 96)
                    }
                    default {
                        calldatacopy(other, cd, 48)
                        cd := add(cd, 48)
                    }
                    fold(buf, 128, level, shr(1, q), dest)
                    dest := add(dest, 96)
                }
                rowEnd := dest
            }
            if or(iszero(eq(cd, end)), iszero(eq(rowEnd, add(rows, 96)))) { revert(0,0) }
            first := mload(add(rows, 32))
            last := mload(add(rows, 64))
        }
    }
}

contract Jsp2PairBenchTest is TestBase {
    event log_named_uint(string key, uint256 val);

    function testPairCostAgainstRustRoot() public {
        PairTreeBench bench = new PairTreeBench();
        bytes memory opening = vm.readFileBinary("test/fixtures/jsp2-tree.bin");
        bytes memory expected = vm.readFileBinary("test/fixtures/jsp2-pair-root.bin");
        (bytes32 first, bytes16 last) = bench.root(opening);
        (, uint64 gasUsed) = VmPairGas(address(vm)).lastCallGas();
        emit log_named_uint("alternative tree execution gas", gasUsed);
        assertEq(keccak256(abi.encodePacked(first, last)), keccak256(expected));
        assertTrue(first != bytes32(opening));
    }
}
