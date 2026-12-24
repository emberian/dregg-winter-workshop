// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

import {TestBase} from "./DreggFiTestHelpers.sol";

interface VmPairGas {
    function lastCallGas() external view returns (uint64, uint64);
}

/// Four co-indexed public planes. Both controls send the 58 positions once.
/// Layout: supplied roots, sorted uint256 positions, 58 ordered tuples of four
/// 512-byte slices, then level-ordered missing siblings per tree. Test only.
/// No PCS, hiding, sampling or check against an authenticated state root.
contract TensorTreeProbe {
    function roots(bool joint, bytes calldata wire) public pure returns (bytes memory result) {
        uint256 planes = joint ? 1 : 4;
        result = new bytes(48 * planes);
        assembly ("memory-safe") {
            // Paired Keccak: high 32 bytes from branch 0 and high 16 from 1.
            // Tag, width, plane, level, position and branch occupy distinct fields.
            function fold(buf, size, tag, level, index, dest) {
                let addr := or(tag, or(shl(72, level), shl(8, index)))
                mstore(buf, addr)
                mstore(dest, index)
                mstore(add(dest, 32), keccak256(buf, size))
                mstore(buf, add(addr, 1))
                mstore(add(dest, 64), keccak256(buf, size))
            }
            let idx := add(wire.offset, mul(planes, 48))
            let payload := add(idx, mul(58, 32))
            let path := add(payload, mul(58, 2048))
            let buf := mload(64)
            let rows := add(buf, 2080)
            let stopPtr := add(rows, mul(58, 96))
            mstore(64, stopPtr)
            let data := add(buf, 32)
            let width := div(2048, planes)
            for { let t := 0 } lt(t, planes) { t := add(t, 1) } {
                // THP1 identifies height 17, 4 planes of 512 bytes.
                let tag := or(shl(224, 0x54485031), or(shl(96, width), shl(80, t)))
                let prev := 0
                for { let i := 0 } lt(i, 58) { i := add(i, 1) } {
                    let q := calldataload(add(idx, mul(32, i)))
                    if or(lt(q, prev), shr(17, q)) { revert(0, 0) }
                    prev := add(q, 1)
                    calldatacopy(data, add(add(payload, mul(2048, i)), mul(512, t)), width)
                    fold(buf, add(width, 32), tag, 0, q, add(rows, mul(96, i)))
                }
                let rowEnd := stopPtr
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
                            calldatacopy(other, path, 48)
                            path := add(path, 48)
                        }
                        fold(buf, 128, tag, level, shr(1, q), dest)
                        dest := add(dest, 96)
                    }
                    rowEnd := dest
                }
                if iszero(eq(rowEnd, add(rows, 96))) { revert(0, 0) }
                mcopy(add(add(result, 32), mul(48, t)), add(rows, 32), 48)
            }
            if iszero(eq(path, add(wire.offset, wire.length))) { revert(0, 0) }
        }
    }

    function check(bool joint, bytes calldata wire) external pure returns (bool) {
        bytes memory expected = roots(joint, wire);
        return keccak256(wire[:expected.length]) == keccak256(expected);
    }
}

contract TensorTreeTest is TestBase {
    event log_named_uint(string key, uint256 val);
    TensorTreeProbe private probe;
    /// 58 increasing 17-bit positions, three bytes each: those of one seeded Quarter opening.
    bytes private constant POSITIONS =
        hex"0024bd00268200585f005d8f0064fa007c9f008929008cc1009a9c00a26d00a42900ab3d00aedc00b4a400bc3300d146"
        hex"00d43400db8100eb4900ef6500f51600f91100f9b200fc9e01077d0111b601148901298201318e01345b0135170138e9"
        hex"0140c70143950144ac0150a70151cf015b21016a6a016aa5017676017a82017cd2018b08018b20018bbd018e64018f11"
        hex"01937c019bd801a35d01b11f01c0bd01c70101c8f901d58501d61501fa72";

    function setUp() public {
        probe = new TensorTreeProbe();
    }

    function _make(bool joint) private view returns (bytes memory wire) {
        bytes memory positions = POSITIONS;
        uint256 count = joint ? 1 : 4;
        uint256 head = count * 48;
        uint256 pos = head + 58 * 32;
        uint256[58] memory indices;
        wire = new bytes(pos + 58 * 2048 + count * 591 * 48);
        for (uint256 i; i < 58; ++i) {
            uint256 q;
            assembly ("memory-safe") {
                q := shr(232, mload(add(add(positions, 32), mul(i, 3))))
                mstore(add(add(add(wire, 32), head), mul(i, 32)), q)
            }
            indices[i] = q;
            // Same public payload under both controls. Each plane has 16 words.
            for (uint256 k; k < 64; ++k) {
                bytes32 x = keccak256(abi.encode(q, k));
                assembly ("memory-safe") { mstore(add(add(wire, 32), pos), x) }
                pos += 32;
            }
        }
        // Sparse fixtures use an addressed empty-subtree digest at every
        // unexpanded position. The verifier still receives each 48-byte digest.
        uint256 n = 58;
        uint256 missing;
        for (uint256 level; level < 17; ++level) {
            uint256 written;
            for (uint256 i; i < n;) {
                uint256 q = indices[i++];
                if (i < n && indices[i] == (q ^ 1)) {
                    ++i;
                } else {
                    for (uint256 t; t < count; ++t) {
                        bytes32 a = keccak256(abi.encode("empty", count, t, level, q ^ 1, uint256(0)));
                        bytes32 b = keccak256(abi.encode("empty", count, t, level, q ^ 1, uint256(1)));
                        uint256 p = pos + (591 * t + missing) * 48;
                        assembly ("memory-safe") {
                            mstore(add(add(wire, 48), p), shr(128, b))
                            mstore(add(add(wire, 32), p), a)
                        }
                    }
                    ++missing;
                }
                indices[written++] = q >> 1;
            }
            n = written;
        }
        assertEq(missing, 591);
        bytes memory roots = probe.roots(joint, wire);
        // Known answers from an independent dictionary-based tree, using
        // web3_sha3 for each branch. This binds plane order and the root format.
        bytes32 expected = joint
            ? bytes32(0x198494020e8202fa860220685e3fed795a138786ecd5a6943fb54d9f4a5f1fcf)
            : bytes32(0x3043005b0b2142ccca26d3e276c752612af85c2bbd8db01f26c1b0b2f423ad54);
        assertEq(keccak256(roots), expected);
        assembly ("memory-safe") { mcopy(add(wire, 32), add(roots, 32), head) }
    }

    function _cost(bool joint) private {
        bytes memory wire = _make(joint);
        bytes memory data = abi.encodeCall(TensorTreeProbe.check, (joint, wire));
        uint256 tokens;
        for (uint256 i; i < data.length; ++i) {
            tokens += data[i] == 0 ? 1 : 4;
        }
        assertTrue(probe.check(joint, wire));
        (, uint256 execution) = VmPairGas(address(vm)).lastCallGas();
        uint256 ordinary = 21000 + 4 * tokens + execution;
        uint256 floor = 21000 + 10 * tokens;
        emit log_named_uint("wire bytes including roots", wire.length);
        emit log_named_uint("calldata bytes", data.length);
        emit log_named_uint("execution gas", execution);
        emit log_named_uint("intrinsic + execution", ordinary);
        emit log_named_uint("floor", floor);
        emit log_named_uint("standalone gas", ordinary > floor ? ordinary : floor);
        uint256 start = (joint ? 1 : 4) * 48 + 58 * 32;
        for (uint256 t; t < 4; ++t) {
            wire[start + t * 512] ^= 0x01;
            assertFalse(probe.check(joint, wire));
            wire[start + t * 512] ^= 0x01;
        }
        // Keep the slice multiset but transpose two entire planes at one position.
        assembly ("memory-safe") {
            let p := add(add(wire, 32), start)
            let tmp := mload(64)
            mcopy(tmp, p, 512)
            mcopy(p, add(p, 512), 512)
            mcopy(add(p, 512), tmp, 512)
        }
        assertFalse(probe.check(joint, wire));
        wire = _make(joint);
        wire[wire.length - 1] ^= 0x01;
        assertFalse(probe.check(joint, wire));
    }

    function test_FourRoots() public {
        _cost(false);
    }

    function test_JointRoot() public {
        _cost(true);
    }
}
