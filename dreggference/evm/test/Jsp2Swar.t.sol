// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

import {IJsp2Tree, VmJsp2Tree} from "./Jsp2Tree.t.sol";
import {IZku1SemVmVerifier} from "./Zku1SemVmVerifier.t.sol";
import {TestBase} from "./DreggFiTestHelpers.sol";

/// Four independent TurboSHAKE256 messages per permutation, transposed by u64 lane.
/// Experimental implementation of the existing JSPQ Merkle subcheck only.
contract SwarTreeProbe {
    function binVerifyJsp2Tree(bytes calldata tree) external pure returns (bool) {
        // Owns scratch memory until the assembly return.
        // 128 state, 1024 rho/pi buffer, 2048 round constants, 2560 pending
        // children, 3072 compacted rows, 9216 pending leaf records.
        assembly {
            function bad() {
                mstore(0, 0x399d2d9b) // InvalidOpening()
                revert(28, 4)
            }
            function broadcast(x) -> z {
                z := mul(x, 0x1000000000000000100000000000000010000000000000001)
            }
            function swap(x) -> y {
                let m := 0x00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff
                x := or(shl(8, and(x, m)), and(shr(8, x), m))
                m := 0x0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff
                x := or(shl(16, and(x, m)), and(shr(16, x), m))
                m := 0x00000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff
                y := or(shl(32, and(x, m)), and(shr(32, x), m))
            }
            function pack(p, stride) -> x {
                let b := add(p, stride)
                let c := add(b, stride)
                let d := add(c, stride)
                x := or(
                    or(shr(192, mload(d)), shl(64, shr(192, mload(c)))),
                    or(shl(128, shr(192, mload(b))), and(mload(p), shl(192, 0xffffffffffffffff)))
                )
            }
            // rho is a rotation within each of the four 64-bit slices.
            function rol(x, n, lo) -> z {
                z := or(and(shl(n, x), not(lo)), and(shr(sub(64, n), x), lo))
            }
            function parity(p) -> z {
                z := xor(
                    xor(mload(p), mload(add(p, 160))),
                    xor(mload(add(p, 320)), xor(mload(add(p, 480)), mload(add(p, 640))))
                )
            }
            function chi(p, out) {
                let a := mload(p)
                let b := mload(add(p, 32))
                let c := mload(add(p, 64))
                let d := mload(add(p, 96))
                let e := mload(add(p, 128))
                mstore(out, xor(a, and(not(b), c)))
                mstore(add(out, 32), xor(b, and(not(c), d)))
                mstore(add(out, 64), xor(c, and(not(d), e)))
                mstore(add(out, 96), xor(d, and(not(e), a)))
                mstore(add(out, 128), xor(e, and(not(a), b)))
            }
            function permute() {
                for { let rc := 2048 } lt(rc, 2432) { rc := add(rc, 32) } {
                    let c0 := parity(128)
                    let c1 := parity(160)
                    let c2 := parity(192)
                    let c3 := parity(224)
                    let c4 := parity(256)
                    let d0 := xor(c4, rol(c1, 1, broadcast(1)))
                    let d1 := xor(c0, rol(c2, 1, broadcast(1)))
                    let d2 := xor(c1, rol(c3, 1, broadcast(1)))
                    let d3 := xor(c2, rol(c4, 1, broadcast(1)))
                    let d4 := xor(c3, rol(c0, 1, broadcast(1)))
                    // Fused theta correction, rho and pi in Jsp2Tree's piTable order.
                    // Inline each rotation to save a jump per lane per round.
                    mstore(1024, xor(mload(128), d0))
                    {
                        let v := xor(mload(320), d1)
                        let mask := broadcast(0xfffffffffff)
                        mstore(1056, or(and(shl(44, v), not(mask)), and(shr(20, v), mask)))
                    }
                    {
                        let v := xor(mload(512), d2)
                        let mask := broadcast(0x7ffffffffff)
                        mstore(1088, or(and(shl(43, v), not(mask)), and(shr(21, v), mask)))
                    }
                    {
                        let v := xor(mload(704), d3)
                        let mask := broadcast(0x1fffff)
                        mstore(1120, or(and(shl(21, v), not(mask)), and(shr(43, v), mask)))
                    }
                    {
                        let v := xor(mload(896), d4)
                        let mask := broadcast(0x3fff)
                        mstore(1152, or(and(shl(14, v), not(mask)), and(shr(50, v), mask)))
                    }
                    {
                        let v := xor(mload(224), d3)
                        let mask := broadcast(0xfffffff)
                        mstore(1184, or(and(shl(28, v), not(mask)), and(shr(36, v), mask)))
                    }
                    {
                        let v := xor(mload(416), d4)
                        let mask := broadcast(0xfffff)
                        mstore(1216, or(and(shl(20, v), not(mask)), and(shr(44, v), mask)))
                    }
                    {
                        let v := xor(mload(448), d0)
                        let mask := broadcast(0x7)
                        mstore(1248, or(and(shl(3, v), not(mask)), and(shr(61, v), mask)))
                    }
                    {
                        let v := xor(mload(640), d1)
                        let mask := broadcast(0x1fffffffffff)
                        mstore(1280, or(and(shl(45, v), not(mask)), and(shr(19, v), mask)))
                    }
                    {
                        let v := xor(mload(832), d2)
                        let mask := broadcast(0x1fffffffffffffff)
                        mstore(1312, or(and(shl(61, v), not(mask)), and(shr(3, v), mask)))
                    }
                    {
                        let v := xor(mload(160), d1)
                        let mask := broadcast(0x1)
                        mstore(1344, or(and(shl(1, v), not(mask)), and(shr(63, v), mask)))
                    }
                    {
                        let v := xor(mload(352), d2)
                        let mask := broadcast(0x3f)
                        mstore(1376, or(and(shl(6, v), not(mask)), and(shr(58, v), mask)))
                    }
                    {
                        let v := xor(mload(544), d3)
                        let mask := broadcast(0x1ffffff)
                        mstore(1408, or(and(shl(25, v), not(mask)), and(shr(39, v), mask)))
                    }
                    {
                        let v := xor(mload(736), d4)
                        let mask := broadcast(0xff)
                        mstore(1440, or(and(shl(8, v), not(mask)), and(shr(56, v), mask)))
                    }
                    {
                        let v := xor(mload(768), d0)
                        let mask := broadcast(0x3ffff)
                        mstore(1472, or(and(shl(18, v), not(mask)), and(shr(46, v), mask)))
                    }
                    {
                        let v := xor(mload(256), d4)
                        let mask := broadcast(0x7ffffff)
                        mstore(1504, or(and(shl(27, v), not(mask)), and(shr(37, v), mask)))
                    }
                    {
                        let v := xor(mload(288), d0)
                        let mask := broadcast(0xfffffffff)
                        mstore(1536, or(and(shl(36, v), not(mask)), and(shr(28, v), mask)))
                    }
                    {
                        let v := xor(mload(480), d1)
                        let mask := broadcast(0x3ff)
                        mstore(1568, or(and(shl(10, v), not(mask)), and(shr(54, v), mask)))
                    }
                    {
                        let v := xor(mload(672), d2)
                        let mask := broadcast(0x7fff)
                        mstore(1600, or(and(shl(15, v), not(mask)), and(shr(49, v), mask)))
                    }
                    {
                        let v := xor(mload(864), d3)
                        let mask := broadcast(0xffffffffffffff)
                        mstore(1632, or(and(shl(56, v), not(mask)), and(shr(8, v), mask)))
                    }
                    {
                        let v := xor(mload(192), d2)
                        let mask := broadcast(0x3fffffffffffffff)
                        mstore(1664, or(and(shl(62, v), not(mask)), and(shr(2, v), mask)))
                    }
                    {
                        let v := xor(mload(384), d3)
                        let mask := broadcast(0x7fffffffffffff)
                        mstore(1696, or(and(shl(55, v), not(mask)), and(shr(9, v), mask)))
                    }
                    {
                        let v := xor(mload(576), d4)
                        let mask := broadcast(0x7fffffffff)
                        mstore(1728, or(and(shl(39, v), not(mask)), and(shr(25, v), mask)))
                    }
                    {
                        let v := xor(mload(608), d0)
                        let mask := broadcast(0x1ffffffffff)
                        mstore(1760, or(and(shl(41, v), not(mask)), and(shr(23, v), mask)))
                    }
                    {
                        let v := xor(mload(800), d1)
                        let mask := broadcast(0x3)
                        mstore(1792, or(and(shl(2, v), not(mask)), and(shr(62, v), mask)))
                    }
                    chi(1024, 128)
                    chi(1184, 288)
                    chi(1344, 448)
                    chi(1504, 608)
                    chi(1664, 768)
                    mstore(128, xor(mload(128), mload(rc)))
                }
            }
            function init() {
                mstore(2048, broadcast(0x8000808b))
                mstore(2080, broadcast(0x800000000000008b))
                mstore(2112, broadcast(0x8000000000008089))
                mstore(2144, broadcast(0x8000000000008003))
                mstore(2176, broadcast(0x8000000000008002))
                mstore(2208, broadcast(0x8000000000000080))
                mstore(2240, broadcast(0x800a))
                mstore(2272, broadcast(0x800000008000000a))
                mstore(2304, broadcast(0x8000000080008081))
                mstore(2336, broadcast(0x8000000000008080))
                mstore(2368, broadcast(0x80000001))
                mstore(2400, broadcast(0x8000000080008008))
            }
            // Return the first six u64 lanes to compact row order.
            function scatter(dest, n) {
                for { let j := 0 } lt(j, 6) { j := add(j, 1) } {
                    let p := add(128, mul(32, j))
                    mstore(p, swap(mload(p)))
                }
                for { let i := 0 } lt(i, n) { i := add(i, 1) } {
                    let p := add(128, mul(i, 8))
                    let row := add(add(dest, 32), mul(i, 96))
                    mcopy(row, p, 8)
                    mcopy(add(row, 8), add(p, 32), 8)
                    mcopy(add(row, 16), add(p, 64), 8)
                    mcopy(add(row, 24), add(p, 96), 8)
                    mcopy(add(row, 32), add(p, 128), 8)
                    mcopy(add(row, 40), add(p, 160), 8)
                }
            }
            function absorb(p, stride, count) {
                for { let j := 0 } lt(j, count) { j := add(j, 1) } {
                    let lane := add(128, mul(j, 32))
                    mstore(lane, xor(mload(lane), swap(pack(add(p, mul(j, 8)), stride))))
                }
            }
            function leaves(cd, n) {
                let prev := 0
                for { let first := 0 } lt(first, n) { first := add(first, 4) } {
                    let batch := sub(n, first)
                    if gt(batch, 4) { batch := 4 }
                    // Unused lanes may contain bytes from the prior group.
                    // All rotations are masked and scatter writes just batch rows.
                    let dest := add(3072, mul(first, 96))
                    calldatacopy(9216, cd, mul(batch, 544))
                    for { let i := 0 } lt(i, batch) { i := add(i, 1) } {
                        let q := mload(add(9216, mul(i, 544)))
                        if or(lt(q, prev), shr(17, q)) { bad() }
                        prev := add(q, 1)
                        mstore(add(dest, mul(i, 96)), q)
                    }
                    cd := add(cd, mul(batch, 544))
                    // Each leaf has 64 data words, followed by index then 0x1a.
                    calldatacopy(128, calldatasize(), 800)
                    for { let p := 9248 } lt(p, 9656) { p := add(p, 136) } {
                        absorb(p, 544, 17)
                        permute()
                    }
                    absorb(9656, 544, 13)
                    mstore(544, xor(mload(544), pack(9240, 544)))
                    mstore(576, xor(mload(576), broadcast(0x1a)))
                    mstore(640, xor(mload(640), broadcast(0x8000000000000000)))
                    permute()
                    scatter(dest, batch)
                }
            }
            function parents(src, rowEnd, cursor, dest, level) -> next, tail, batch {
                for {} and(lt(src, rowEnd), lt(batch, 4)) { batch := add(batch, 1) } {
                    let q := mload(src)
                    let parent := shr(1, q)
                    let p := add(2560, mul(128, batch))
                    mstore(p, parent)
                    let side := mul(48, and(q, 1))
                    mcopy(add(add(p, 32), side), add(src, 32), 48)
                    src := add(src, 96)
                    let other := add(p, sub(80, side))
                    switch and(lt(src, rowEnd), eq(mload(src), xor(q, 1)))
                    case 1 {
                        mcopy(other, add(src, 32), 48)
                        src := add(src, 96)
                    }
                    default {
                        calldatacopy(other, cursor, 48)
                        cursor := add(cursor, 48)
                    }
                    mstore(add(dest, mul(96, batch)), parent)
                }
                // Children || tree 0 || level || index, domain 0x1b.
                calldatacopy(128, calldatasize(), 800)
                absorb(2592, 128, 12)
                mstore(544, broadcast(level))
                mstore(576, pack(2584, 128))
                mstore(608, broadcast(0x1b))
                mstore(640, broadcast(0x8000000000000000))
                permute()
                scatter(dest, batch)
                next := src
                tail := cursor
            }
            if iszero(eq(calldataload(4), 32)) { bad() }
            let n := calldataload(add(tree.offset, 48))
            if or(iszero(n), gt(n, 58)) { bad() }
            let start := add(tree.offset, 80)
            let cursor := add(start, mul(n, 544))
            let end := add(tree.offset, tree.length)
            if or(gt(cursor, end), mod(sub(end, cursor), 48)) { bad() }
            init()
            leaves(start, n)
            let rowEnd := add(3072, mul(n, 96))
            for { let level := 1 } lt(level, 18) { level := add(level, 1) } {
                let dest := 3072
                for { let src := 3072 } lt(src, rowEnd) {} {
                    let batch
                    src, cursor, batch := parents(src, rowEnd, cursor, dest, level)
                    dest := add(dest, mul(96, batch))
                }
                rowEnd := dest
            }
            if or(iszero(eq(cursor, end)), iszero(eq(rowEnd, 3168))) { bad() }
            mstore(
                0,
                and(eq(mload(3104), calldataload(tree.offset)), eq(mload(3120), calldataload(add(tree.offset, 16))))
            )
            return(0, 32)
        }
    }
}

contract Jsp2SwarTest is TestBase {
    event log_named_uint(string key, uint256 val);
    IJsp2Tree private constant scalar = IJsp2Tree(address(0xb170));
    IJsp2Tree private constant swar = IJsp2Tree(address(0xb172));

    function setUp() public {
        vm.etch(address(scalar), vm.readFileBinary("artifacts/Jsp2Tree.bin"));
        vm.etch(address(swar), type(SwarTreeProbe).runtimeCode);
    }

    function fixture() private view returns (bytes memory) {
        return vm.readFileBinary("test/fixtures/jsp2-tree.bin");
    }

    function test_CompareUnchangedOpening() public {
        bytes memory opening = fixture();
        assertTrue(scalar.binVerifyJsp2Tree(opening));
        (, uint256 baseline) = VmJsp2Tree(address(vm)).lastCallGas();
        assertTrue(swar.binVerifyJsp2Tree(opening));
        (, uint256 packed) = VmJsp2Tree(address(vm)).lastCallGas();
        // Keep the original threefold gas ceiling against the measured
        // scalar reference. Faster scalar code must not fail the SWAR test.
        assertTrue(3 * packed < 32_385_074);
        assertTrue(packed < baseline);
        assertTrue(address(swar).code.length <= 24576);
        bytes memory data = abi.encodeCall(IJsp2Tree.binVerifyJsp2Tree, (opening));
        uint256 tokens;
        for (uint256 i; i < data.length; ++i) {
            tokens += data[i] == 0 ? 1 : 4;
        }
        emit log_named_uint("Opening bytes", opening.length);
        emit log_named_uint("ABI calldata bytes", data.length);
        emit log_named_uint("Ordinary intrinsic gas", 21000 + 4 * tokens);
        emit log_named_uint("Calldata floor", 21000 + 10 * tokens);
        emit log_named_uint("Lean scalar execution gas", baseline);
        emit log_named_uint("SWAR execution gas", packed);
        emit log_named_uint("Lean scalar runtime bytes", address(scalar).code.length);
        emit log_named_uint("SWAR runtime bytes", address(swar).code.length);
    }

    // The four adjacent leaves at the right edge yield the same root for each
    // prefix length. The unqueried leaves are supplied via the merged path.
    function test_AllLaneCounts() public {
        IZku1SemVmVerifier z = IZku1SemVmVerifier(address(0xb171));
        vm.etch(address(z), vm.readFileBinary("artifacts/Zku1SemVmVerifier.bin"));
        uint256 first = (1 << 17) - 4;
        bytes[4] memory leaf;
        bytes[4] memory hashes;
        for (uint256 i; i < 4; ++i) {
            leaf[i] = new bytes(512);
            leaf[i][511 - i] = bytes1(uint8(i + 1));
            hashes[i] = z.binHashLeaf(0, first + i, leaf[i]);
        }
        bytes memory upper = new bytes(15 * 48);
        bytes memory right = z.binHashNode(0, 1, (first + 2) / 2, bytes.concat(hashes[2], hashes[3]));
        bytes memory root = z.binPathRoot(0, first, leaf[0], bytes.concat(hashes[1], right, upper));
        bytes memory records;
        for (uint256 n = 1; n <= 4; ++n) {
            records = bytes.concat(records, bytes32(first + n - 1), leaf[n - 1]);
            bytes memory path = upper;
            if (n == 1) path = bytes.concat(hashes[1], right, upper);
            if (n == 2) path = bytes.concat(right, upper);
            if (n == 3) path = bytes.concat(hashes[3], upper);
            bytes memory opening = abi.encodePacked(root, n, records, path);
            assertTrue(scalar.binVerifyJsp2Tree(opening));
            assertTrue(swar.binVerifyJsp2Tree(opening));
            opening[80 + 544 * n - 1] ^= 0x01;
            assertFalse(swar.binVerifyJsp2Tree(opening));
        }
    }

    function test_RootLeafAndPath() public view {
        bytes memory opening = fixture();
        uint256[5] memory offsets = [uint256(0), 47, 112, 80 + 57 * 544 + 511, opening.length - 1];
        for (uint256 i; i < offsets.length; ++i) {
            opening[offsets[i]] ^= 0x80;
            assertFalse(swar.binVerifyJsp2Tree(opening));
            opening[offsets[i]] ^= 0x80;
        }
    }

    function malformed(bytes memory opening) private {
        vm.expectRevert(bytes4(keccak256("InvalidOpening()")));
        swar.binVerifyJsp2Tree(opening);
    }

    function test_FrameAndIndexChecks() public {
        bytes memory opening = fixture();
        malformed(bytes.concat(opening, new bytes(48)));
        assembly ("memory-safe") { mstore(opening, sub(mload(opening), 48)) }
        malformed(opening);
        opening = fixture();
        assembly ("memory-safe") {
            mstore(add(opening, 112), mload(add(opening, 656)))
        }
        malformed(opening);
        assembly ("memory-safe") { mstore(add(opening, 112), 131072) }
        malformed(opening);
        assembly ("memory-safe") { mstore(add(opening, 80), 59) }
        malformed(opening);
        assembly ("memory-safe") { mstore(add(opening, 80), 0) }
        malformed(opening);
    }
}
