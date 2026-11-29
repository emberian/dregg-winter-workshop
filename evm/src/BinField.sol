// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity ^0.8.30;

/// Arithmetic of dsig's binary fields in EVM bytecode, for measuring what the verifier's field
/// operations cost on chain. The EVM has no carryless multiplication, so an element of
/// GF(2^64) = GF(2)[X] / (X^64 + X^4 + X^3 + X + 1) is held "spread": coefficient i in bit 4i of
/// one word. An integer product of a spread word and at most 15 spread coefficients then has the
/// carryless product's coefficients in the low bit of each nibble (a nibble sums at most 15 ones,
/// so nothing carries between nibbles).
///
/// GF(2^320) = GF(2^64)[Y] / (Y^5 + Y^2 + 1) is five spread words in memory.
library BinField {
    uint256 internal constant ONES = 0x1111111111111111111111111111111111111111111111111111111111111111;

    /// Spread the low 64 bits of `x`: bit i to bit 4i.
    function spread(uint256 x) internal pure returns (uint256 r) {
        assembly ("memory-safe") {
            r := and(x, 0xffffffffffffffff)
            r := and(or(r, shl(96, r)), 0x000000000000000000000000ffffffff000000000000000000000000ffffffff)
            r := and(or(r, shl(48, r)), 0x000000000000ffff000000000000ffff000000000000ffff000000000000ffff)
            r := and(or(r, shl(24, r)), 0x000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff)
            r := and(or(r, shl(12, r)), 0x000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f)
            r := and(or(r, shl(6, r)), 0x0303030303030303030303030303030303030303030303030303030303030303)
            r := and(or(r, shl(3, r)), 0x1111111111111111111111111111111111111111111111111111111111111111)
        }
    }

    /// The inverse of `spread`.
    function unspread(uint256 r) internal pure returns (uint256 x) {
        assembly ("memory-safe") {
            x := and(r, 0x1111111111111111111111111111111111111111111111111111111111111111)
            x := and(or(x, shr(3, x)), 0x0303030303030303030303030303030303030303030303030303030303030303)
            x := and(or(x, shr(6, x)), 0x000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f000f)
            x := and(or(x, shr(12, x)), 0x000000ff000000ff000000ff000000ff000000ff000000ff000000ff000000ff)
            x := and(or(x, shr(24, x)), 0x000000000000ffff000000000000ffff000000000000ffff000000000000ffff)
            x := and(or(x, shr(48, x)), 0x000000000000000000000000ffffffff000000000000000000000000ffffffff)
            x := and(or(x, shr(96, x)), 0xffffffffffffffff)
        }
    }

    /// The carryless product of two spread words, as a spread 512-bit value `(hi, lo)`.
    function clmul(uint256 a, uint256 b) internal pure returns (uint256 hi, uint256 lo) {
        assembly ("memory-safe") {
            let m := 0x1111111111111111111111111111111111111111111111111111111111111111
            let c := 0xfffffffffffffff
            // Coefficients 0..14 of b.
            let p := and(b, c)
            lo := mul(a, p)
            let mm := mulmod(a, p, not(0))
            hi := and(sub(sub(mm, lo), lt(mm, lo)), m)
            lo := and(lo, m)
            // Coefficients 15..29, 30..44, 45..59 and 60..63, each product shifted to its place.
            let l
            let h
            p := and(shr(60, b), c)
            l := mul(a, p)
            mm := mulmod(a, p, not(0))
            h := and(sub(sub(mm, l), lt(mm, l)), m)
            l := and(l, m)
            lo := xor(lo, shl(60, l))
            hi := xor(hi, or(shl(60, h), shr(196, l)))
            p := and(shr(120, b), c)
            l := mul(a, p)
            mm := mulmod(a, p, not(0))
            h := and(sub(sub(mm, l), lt(mm, l)), m)
            l := and(l, m)
            lo := xor(lo, shl(120, l))
            hi := xor(hi, or(shl(120, h), shr(136, l)))
            p := and(shr(180, b), c)
            l := mul(a, p)
            mm := mulmod(a, p, not(0))
            h := and(sub(sub(mm, l), lt(mm, l)), m)
            l := and(l, m)
            lo := xor(lo, shl(180, l))
            hi := xor(hi, or(shl(180, h), shr(76, l)))
            p := and(shr(240, b), c)
            l := mul(a, p)
            mm := mulmod(a, p, not(0))
            h := and(sub(sub(mm, l), lt(mm, l)), m)
            l := and(l, m)
            lo := xor(lo, shl(240, l))
            hi := xor(hi, or(shl(240, h), shr(16, l)))
        }
    }

    /// Reduce a spread 512-bit polynomial modulo X^64 + X^4 + X^3 + X + 1.
    function reduce(uint256 hi, uint256 lo) internal pure returns (uint256 r) {
        assembly ("memory-safe") {
            // X^64 = X^4 + X^3 + X + 1; what the three shifts push past bit 255 is folded once more.
            let o := xor(shr(252, hi), xor(shr(244, hi), shr(240, hi)))
            r := xor(lo, xor(hi, xor(shl(4, hi), xor(shl(12, hi), shl(16, hi)))))
            r := xor(r, xor(o, xor(shl(4, o), xor(shl(12, o), shl(16, o)))))
        }
    }

    /// Multiplication in GF(2^64), spread operands and result.
    function mul64(uint256 a, uint256 b) internal pure returns (uint256) {
        (uint256 hi, uint256 lo) = clmul(a, b);
        return reduce(hi, lo);
    }

    /// Multiplication in GF(2^128) = GF(2^64)[X] / (X^2 + YX + 1), `Y` the generator of GF(2^64):
    /// the field of the reference aggregator and of the proposed MULFIELD opcode, here in
    /// bytecode for comparison. `(a0, a1)` is `a0 + a1 X`, spread. Three carryless products.
    function mul128(uint256 a0, uint256 a1, uint256 b0, uint256 b1) internal pure returns (uint256 c0, uint256 c1) {
        (uint256 h0, uint256 l0) = clmul(a0, b0);
        (uint256 h1, uint256 l1) = clmul(a1, b1);
        (uint256 hm, uint256 lm) = clmul(a0 ^ a1, b0 ^ b1);
        // X^2 = YX + 1: a1 b1 goes to the constant term, and times Y (one coefficient up) to X's.
        c0 = reduce(h0 ^ h1, l0 ^ l1);
        c1 = reduce(hm ^ h0 ^ h1 ^ (h1 << 4 | l1 >> 252), lm ^ l0 ^ l1 ^ (l1 << 4));
    }

    /// Multiplication in GF(2^320): `out = a * b`, each a pointer to five spread words. `out` may
    /// alias an operand. Fifteen carryless products (Karatsuba on the five limbs), the fold by
    /// Y^5 = Y^2 + 1, and five reductions, as in the Rust implementation.
    function mulExt(uint256 out, uint256 a, uint256 b) internal pure {
        uint256[18] memory t; // the nine unreduced coefficients, (hi, lo) each
        assembly ("memory-safe") {
            function cl(x, y) -> hi, lo {
                let m := 0x1111111111111111111111111111111111111111111111111111111111111111
                let c := 0xfffffffffffffff
                let p := and(y, c)
                lo := mul(x, p)
                let mm := mulmod(x, p, not(0))
                hi := and(sub(sub(mm, lo), lt(mm, lo)), m)
                lo := and(lo, m)
                let l
                let h
                p := and(shr(60, y), c)
                l := mul(x, p)
                mm := mulmod(x, p, not(0))
                h := and(sub(sub(mm, l), lt(mm, l)), m)
                l := and(l, m)
                lo := xor(lo, shl(60, l))
                hi := xor(hi, or(shl(60, h), shr(196, l)))
                p := and(shr(120, y), c)
                l := mul(x, p)
                mm := mulmod(x, p, not(0))
                h := and(sub(sub(mm, l), lt(mm, l)), m)
                l := and(l, m)
                lo := xor(lo, shl(120, l))
                hi := xor(hi, or(shl(120, h), shr(136, l)))
                p := and(shr(180, y), c)
                l := mul(x, p)
                mm := mulmod(x, p, not(0))
                h := and(sub(sub(mm, l), lt(mm, l)), m)
                l := and(l, m)
                lo := xor(lo, shl(180, l))
                hi := xor(hi, or(shl(180, h), shr(76, l)))
                p := and(shr(240, y), c)
                l := mul(x, p)
                mm := mulmod(x, p, not(0))
                h := and(sub(sub(mm, l), lt(mm, l)), m)
                l := and(l, m)
                lo := xor(lo, shl(240, l))
                hi := xor(hi, or(shl(240, h), shr(16, l)))
            }
            function red(hi, lo) -> r {
                let o := xor(shr(252, hi), xor(shr(244, hi), shr(240, hi)))
                r := xor(lo, xor(hi, xor(shl(4, hi), xor(shl(12, hi), shl(16, hi)))))
                r := xor(r, xor(o, xor(shl(4, o), xor(shl(12, o), shl(16, o)))))
            }
            // t[2k], t[2k+1] accumulate coefficient k of the product in Y.
            function acc(tp, k, hi, lo) {
                let at := add(tp, shl(6, k))
                mstore(at, xor(mload(at), hi))
                mstore(add(at, 32), xor(mload(add(at, 32)), lo))
            }
            for { let i := 0 } lt(i, 576) { i := add(i, 32) } { mstore(add(t, i), 0) }
            // d_i = a_i b_i contributes to coefficients 2i, and to every cross term below.
            // k(i, j) = (a_i + a_j)(b_i + b_j) + d_i + d_j is coefficient i + j's cross term.
            for { let i := 0 } lt(i, 5) { i := add(i, 1) } {
                let ai := mload(add(a, shl(5, i)))
                let bi := mload(add(b, shl(5, i)))
                let hi, lo := cl(ai, bi)
                acc(t, shl(1, i), hi, lo)
                for { let j := 0 } lt(j, 5) { j := add(j, 1) } {
                    if iszero(eq(i, j)) { acc(t, add(i, j), hi, lo) }
                }
                for { let j := add(i, 1) } lt(j, 5) { j := add(j, 1) } {
                    let h2, l2 := cl(xor(ai, mload(add(a, shl(5, j)))), xor(bi, mload(add(b, shl(5, j)))))
                    acc(t, add(i, j), h2, l2)
                }
            }
            // Y^5 = Y^2 + 1, Y^6 = Y^3 + Y, Y^7 = Y^4 + Y^2, Y^8 = Y^3 + Y^2 + 1.
            function coeff(tp, k) -> hi, lo {
                hi := mload(add(tp, shl(6, k)))
                lo := mload(add(add(tp, shl(6, k)), 32))
            }
            let h0, l0 := coeff(t, 0)
            let h1, l1 := coeff(t, 1)
            let h2, l2 := coeff(t, 2)
            let h3, l3 := coeff(t, 3)
            let h4, l4 := coeff(t, 4)
            {
                let h, l := coeff(t, 5)
                h0 := xor(h0, h) l0 := xor(l0, l) h2 := xor(h2, h) l2 := xor(l2, l)
                h, l := coeff(t, 6)
                h1 := xor(h1, h) l1 := xor(l1, l) h3 := xor(h3, h) l3 := xor(l3, l)
                h, l := coeff(t, 7)
                h2 := xor(h2, h) l2 := xor(l2, l) h4 := xor(h4, h) l4 := xor(l4, l)
                h, l := coeff(t, 8)
                h0 := xor(h0, h) l0 := xor(l0, l) h2 := xor(h2, h) l2 := xor(l2, l) h3 := xor(h3, h) l3 := xor(l3, l)
            }
            mstore(out, red(h0, l0))
            mstore(add(out, 32), red(h1, l1))
            mstore(add(out, 64), red(h2, l2))
            mstore(add(out, 96), red(h3, l3))
            mstore(add(out, 128), red(h4, l4))
        }
    }
}
