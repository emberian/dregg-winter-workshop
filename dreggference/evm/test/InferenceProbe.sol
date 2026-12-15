// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

/// Benchmark only. Pin a particular matrix, mask and authorized query before
/// accepting an answer. Their provenance, the mask derivation and any payment
/// remain external. The supplied hash is over the first 1,664 bytes.
contract InferenceProbe {
    bytes32 private immutable anchor;

    constructor(bytes32 expected) {
        anchor = expected;
    }

    // Raw packet, no selector. 128 BE32 rows, W[k,j]+1 at bits 2j..2j+1,
    // then BE64 mask[16], encrypted query[128], encrypted answer[16].
    fallback(bytes calldata data) external returns (bytes memory) {
        require(data.length == 1792 && keccak256(data[:1664]) == anchor);
        assembly ("memory-safe") {
            let q := 288230373735792641
            // Validate eight packed trit rows at once.
            for { let p := 0 } lt(p, 512) { p := add(p, 32) } {
                let w := calldataload(p)
                if and(and(w, shr(1, w)), div(not(0), 3)) { revert(0, 0) }
            }
            // Four residues at once. A high bit is invalid. Otherwise adding
            // 2^63-q sets a lane's high bit precisely when x >= q, without carry.
            let ones := div(not(0), sub(shl(64, 1), 1))
            let high := shl(63, ones)
            let offset := mul(ones, sub(shl(63, 1), q))
            for { let p := 512 } lt(p, 1792) { p := add(p, 32) } {
                let x := calldataload(p)
                if and(or(x, add(x, offset)), high) { revert(0, 0) }
            }
            let sums := mload(64)
            mstore(64, add(sums, 192))
            let s0 := 0
            let s1 := 0
            let s2 := 0
            let s3 := 0
            let s4 := 0
            let s5 := 0
            let low := add(3, add(shl(84, 3), shl(168, 3)))
            // Encoding W+1 adds sum(x) to every column. Add 128*q first
            // to keep the correction unsigned. Unroll two rows per iteration.
            let bias := mul(q, 128)
            for { let r := 0 } lt(r, 512) { r := add(r, 8) } {
                {
                    let w := shr(224, calldataload(r))
                    let x := shr(192, calldataload(add(640, mul(2, r))))
                    bias := sub(bias, x)
                    // Three copies shifted by 72 align columns j, j+6, j+12
                    // in 84-bit lanes. Each sum < 128 * 2 * q < 2^66.
                    let a := mul(w, add(1, add(shl(72, 1), shl(144, 1))))
                    s0 := add(s0, mul(and(a, low), x))
                    s1 := add(s1, mul(and(shr(2, a), low), x))
                    s2 := add(s2, mul(and(shr(4, a), low), x))
                    s3 := add(s3, mul(and(shr(6, a), low), x))
                    s4 := add(s4, mul(and(shr(8, a), low), x))
                    s5 := add(s5, mul(and(shr(10, a), low), x))
                }
                {
                    let w := shr(224, calldataload(add(r, 4)))
                    let x := shr(192, calldataload(add(648, mul(2, r))))
                    bias := sub(bias, x)
                    let a := mul(w, add(1, add(shl(72, 1), shl(144, 1))))
                    s0 := add(s0, mul(and(a, low), x))
                    s1 := add(s1, mul(and(shr(2, a), low), x))
                    s2 := add(s2, mul(and(shr(4, a), low), x))
                    s3 := add(s3, mul(and(shr(6, a), low), x))
                    s4 := add(s4, mul(and(shr(8, a), low), x))
                    s5 := add(s5, mul(and(shr(10, a), low), x))
                }
            }
            mstore(sums, s0)
            mstore(add(sums, 32), s1)
            mstore(add(sums, 64), s2)
            mstore(add(sums, 96), s3)
            mstore(add(sums, 128), s4)
            mstore(add(sums, 160), s5)
            for { let j := 0 } lt(j, 16) { j := add(j, 1) } {
                let packed := mload(add(sums, mul(32, mod(j, 6))))
                let v := and(shr(mul(84, div(j, 6)), packed), sub(shl(84, 1), 1))
                let mask := shr(192, calldataload(add(512, mul(j, 8))))
                let ans := shr(192, calldataload(add(1664, mul(j, 8))))
                if iszero(eq(mod(add(add(v, bias), mask), q), ans)) { revert(0, 0) }
            }
        }
        return abi.encode(true);
    }
}
