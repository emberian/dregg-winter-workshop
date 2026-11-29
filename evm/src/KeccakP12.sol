// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity ^0.8.30;

/// Keccak-p[1600, 12] (the last twelve rounds of Keccak-f[1600]) and dsig's TurboSHAKE256 Merkle
/// node hash, in EVM bytecode: the EVM's KECCAK256 opcode is the 24-round sponge with other
/// padding and cannot compute them. The state is 25 words in memory, one 64-bit lane each.
///
/// This is a compact looped implementation, written to measure the order of the cost; unrolling
/// the loops would save a constant factor.
library KeccakP12 {
    /// Lane `i` after rho and pi comes from lane `PI >> 8i` rotated left by `RHO >> 8i`.
    uint256 internal constant PI = 0x150f0e080217110b050414130d070116100a090318120c0600;
    uint256 internal constant RHO = 0x022927373e380f0a241b12081906013d2d03141c0e152b2c00;
    /// Round constants 12..23, four to a word, the earliest lowest.
    uint256 internal constant RC0 = 0x80000000000080038000000000008089800000000000008b000000008000808b;
    uint256 internal constant RC1 = 0x800000008000000a000000000000800a80000000000000808000000000008002;
    uint256 internal constant RC2 = 0x8000000080008008000000008000000180000000000080808000000080008081;

    /// Permute the state at `s` in place. Uses the 25 words at `tmp` as scratch.
    function permute(uint256 s, uint256 tmp) internal pure {
        assembly ("memory-safe") {
            let mask := 0xffffffffffffffff
            for { let r := 0 } lt(r, 12) { r := add(r, 1) } {
                // theta: column parities, then d_x = c_(x-1) ^ rotl(c_(x+1), 1).
                let c0 := xor(xor(xor(mload(s), mload(add(s, 160))), xor(mload(add(s, 320)), mload(add(s, 480)))), mload(add(s, 640)))
                let c1 := xor(xor(xor(mload(add(s, 32)), mload(add(s, 192))), xor(mload(add(s, 352)), mload(add(s, 512)))), mload(add(s, 672)))
                let c2 := xor(xor(xor(mload(add(s, 64)), mload(add(s, 224))), xor(mload(add(s, 384)), mload(add(s, 544)))), mload(add(s, 704)))
                let c3 := xor(xor(xor(mload(add(s, 96)), mload(add(s, 256))), xor(mload(add(s, 416)), mload(add(s, 576)))), mload(add(s, 736)))
                let c4 := xor(xor(xor(mload(add(s, 128)), mload(add(s, 288))), xor(mload(add(s, 448)), mload(add(s, 608)))), mload(add(s, 768)))
                // d_0..d_4 at tmp + 800.., read back by column below.
                mstore(add(tmp, 800), xor(c4, and(or(shl(1, c1), shr(63, c1)), mask)))
                mstore(add(tmp, 832), xor(c0, and(or(shl(1, c2), shr(63, c2)), mask)))
                mstore(add(tmp, 864), xor(c1, and(or(shl(1, c3), shr(63, c3)), mask)))
                mstore(add(tmp, 896), xor(c2, and(or(shl(1, c4), shr(63, c4)), mask)))
                mstore(add(tmp, 928), xor(c3, and(or(shl(1, c0), shr(63, c0)), mask)))
                // rho and pi, with theta's d applied as each lane is read.
                for { let i := 0 } lt(i, 25) { i := add(i, 1) } {
                    let from := and(shr(shl(3, i), PI), 0xff)
                    let n := and(shr(shl(3, i), RHO), 0xff)
                    let v := xor(mload(add(s, shl(5, from))), mload(add(add(tmp, 800), shl(5, mod(from, 5)))))
                    mstore(add(tmp, shl(5, i)), and(or(shl(n, v), shr(sub(64, n), v)), mask))
                }
                // chi, a plane at a time.
                for { let y := 0 } lt(y, 800) { y := add(y, 160) } {
                    let b0 := mload(add(tmp, y))
                    let b1 := mload(add(tmp, add(y, 32)))
                    let b2 := mload(add(tmp, add(y, 64)))
                    let b3 := mload(add(tmp, add(y, 96)))
                    let b4 := mload(add(tmp, add(y, 128)))
                    mstore(add(s, y), xor(b0, and(not(b1), b2)))
                    mstore(add(s, add(y, 32)), xor(b1, and(not(b2), b3)))
                    mstore(add(s, add(y, 64)), xor(b2, and(not(b3), b4)))
                    mstore(add(s, add(y, 96)), xor(b3, and(not(b4), b0)))
                    mstore(add(s, add(y, 128)), xor(b4, and(not(b0), b1)))
                }
                // iota.
                let rc := RC0
                if gt(r, 3) { rc := RC1 }
                if gt(r, 7) { rc := RC2 }
                mstore(s, xor(mload(s), and(shr(shl(6, and(r, 3)), rc), mask)))
            }
        }
    }

    /// dsig's Merkle node: TurboSHAKE256(left | right, domain 0x1B) truncated to 50 bytes, for
    /// 50-byte children given as the first 50 bytes at `left` and `right`. Returns the digest
    /// left-aligned in two words (32 + 18 bytes).
    function hashNode(uint256 left, uint256 right) internal pure returns (bytes32 d0, bytes32 d1) {
        uint256[25] memory s;
        uint256[30] memory tmp;
        bytes memory block_ = new bytes(136);
        assembly ("memory-safe") {
            let b := add(block_, 32)
            mstore(b, mload(left))
            mstore(add(b, 32), mload(add(left, 32)))
            mstore(add(b, 50), mload(right))
            mstore(add(b, 82), mload(add(right, 32)))
            // Domain byte at 100, zeros to 134, 0x80 at 135.
            mstore(add(b, 100), shl(248, 0x1b))
            mstore(add(b, 104), 0)
            mstore8(add(b, 135), 0x80)
            // Lanes are little endian: reverse each 8-byte group of the 136-byte rate.
            for { let i := 0 } lt(i, 17) { i := add(i, 1) } {
                let v := shr(192, mload(add(b, shl(3, i))))
                v := or(shl(8, and(v, 0x00ff00ff00ff00ff)), and(shr(8, v), 0x00ff00ff00ff00ff))
                v := or(shl(16, and(v, 0x0000ffff0000ffff)), and(shr(16, v), 0x0000ffff0000ffff))
                v := or(shl(32, and(v, 0xffffffff)), shr(32, v))
                mstore(add(s, shl(5, i)), v)
            }
        }
        uint256 sp;
        uint256 tp;
        assembly ("memory-safe") {
            sp := s
            tp := tmp
        }
        permute(sp, tp);
        assembly ("memory-safe") {
            // Squeeze 50 bytes: lanes 0..6 little endian.
            let b := add(block_, 32)
            for { let i := 0 } lt(i, 7) { i := add(i, 1) } {
                let v := mload(add(s, shl(5, i)))
                v := or(shl(8, and(v, 0x00ff00ff00ff00ff)), and(shr(8, v), 0x00ff00ff00ff00ff))
                v := or(shl(16, and(v, 0x0000ffff0000ffff)), and(shr(16, v), 0x0000ffff0000ffff))
                v := or(shl(32, and(v, 0xffffffff)), shr(32, v))
                mstore(add(b, shl(3, i)), shl(192, v))
            }
            d0 := mload(b)
            d1 := and(mload(add(b, 32)), shl(112, not(0)))
        }
    }
}
