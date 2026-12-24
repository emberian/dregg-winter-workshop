// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

import {IBinPcsTerminal} from "./BinPcsTerminal.t.sol";

interface IQuarterTree {
    function verifyQuarterTree(bytes calldata opening) external view returns (bool);
}

/// Fixture harness. The enclosing verifier supplies the transcript prefix, claim,
/// committed root and sampled indices. The opening uses expanded 64-word leaves.
abstract contract QuarterTerminal {
    error InvalidQuarterTree();
    error InvalidQuarterFold(uint256 query);

    function check(bytes memory segment, bytes memory tree) internal view returns (uint256[135] memory answers) {
        answers = IBinPcsTerminal(address(0xB1C5)).binPcsTerminal(segment);
        if (!IQuarterTree(address(0xB170)).verifyQuarterTree(tree)) revert InvalidQuarterTree();
        checkFolds(segment, tree, answers);
    }

    function checkFolds(bytes memory segment, bytes memory tree, uint256[135] memory answers) internal pure {
        require(segment.length == 12152 && tree.length >= 80);
        uint256 count;
        assembly ("memory-safe") { count := mload(add(tree, 80)) }
        require(count > 0 && count <= 58 && tree.length >= 80 + 544 * count);
        uint256[5][257] memory poly;
        uint256[5][256] memory work;
        uint256[24][15] memory rows;
        bytes4 badFold = InvalidQuarterFold.selector;
        assembly ("memory-safe") {
            // Solidity represents nested fixed-size memory arrays by pointers.
            function at(p, i) -> r { r := mload(add(p, shl(5, i))) }
            function le(p) -> x {
                x := shr(192, mload(p))
                x := or(shl(8, and(x, 0xff00ff00ff00ff)), and(shr(8, x), 0xff00ff00ff00ff))
                x := or(shl(16, and(x, 0xffff0000ffff)), and(shr(16, x), 0xffff0000ffff))
                x := or(shl(32, and(x, 0xffffffff)), shr(32, x))
            }
            // Split both operands into residues modulo five. Each product
            // column has at most 13 summands, so carries fit between columns.
            // y can hold two independent limbs 128 bits apart. Each
            // ordinary 64-by-64 multiplication stays in its own half.
            function products(x, y) -> z {
                let mask := 0x1084210842108421
                let a := and(x, mask)
                let b := and(x, shl(1, mask))
                let c := and(x, shl(2, mask))
                let d := and(x, shl(3, mask))
                let e := and(x, shl(4, mask))
                mask := or(mask, shl(128, mask))
                let u := and(y, mask)
                let v := and(y, shl(1, mask))
                let w := and(y, shl(2, mask))
                let s := and(y, shl(3, mask))
                let t := and(y, shl(4, mask))
                mask := 0x2108421084210842108421084210842121084210842108421084210842108421
                z := and(mask, xor(xor(mul(a, u), mul(b, t)), xor(mul(c, s), xor(mul(d, w), mul(e, v)))))
                z := xor(
                    z,
                    and(shl(1, mask), xor(xor(mul(a, v), mul(b, u)), xor(mul(c, t), xor(mul(d, s), mul(e, w)))))
                )
                z := xor(
                    z,
                    and(shl(2, mask), xor(xor(mul(a, w), mul(b, v)), xor(mul(c, u), xor(mul(d, t), mul(e, s)))))
                )
                z := xor(
                    z,
                    and(
                        0x842108421084210842108421084210808421084210842108421084210842108,
                        xor(xor(mul(a, s), mul(b, w)), xor(mul(c, v), xor(mul(d, u), mul(e, t))))
                    )
                )
                z := xor(
                    z,
                    and(
                        0x1084210842108421084210842108421010842108421084210842108421084210,
                        xor(xor(mul(a, t), mul(b, s)), xor(mul(c, w), xor(mul(d, v), mul(e, u))))
                    )
                )
            }
            function reduce(p) -> z {
                z := and(p, 0xffffffffffffffffffffffffffffffff)
                // X^64 = X^4 + X^3 + X + 1. Repeat for overflow.
                let h := shr(64, z)
                let k := xor(h, shl(1, h))
                z := xor(and(z, 0xffffffffffffffff), xor(k, shl(3, k)))
                h := shr(64, z)
                k := xor(h, shl(1, h))
                z := xor(and(z, 0xffffffffffffffff), xor(k, shl(3, k)))
            }
            function times(x, y) -> z { z := reduce(products(x, y)) }
            function domain(tab) {
                let row := at(tab, 0)
                for { let i := 0 } lt(i, 24) { i := add(i, 1) } {
                    mstore(add(row, mul(i, 32)), shl(i, 1))
                }
                for { let r := 1 } lt(r, 15) { r := add(r, 1) } {
                    let next := at(tab, r)
                    let x := at(row, 1)
                    x := xor(times(x, x), x)
                    let inv := x
                    for { let i := 0 } lt(i, 62) { i := add(i, 1) } {
                        inv := times(times(inv, inv), x)
                    }
                    inv := times(inv, inv)
                    for { let i := 0 } lt(i, sub(24, r)) { i := add(i, 1) } {
                        let y := at(row, add(i, 1))
                        mstore(add(next, mul(i, 32)), times(xor(times(y, y), y), inv))
                    }
                    row := next
                }
            }
            function point(tab, r, q) -> x {
                let row := at(tab, r)
                x := at(row, sub(23, r))
                for {} q {
                    q := shr(1, q)
                    row := add(row, 32)
                } {
                    if and(q, 1) { x := xor(x, mload(row)) }
                }
            }
            // a + (a+b)*(alpha + beta*y + x), reducing Y^5 to Y^2+1.
            function fold(dst, a, b, ch, x, y) {
                let tmp := mload(64)
                calldatacopy(tmp, calldatasize(), 288)
                // Build the weight once. Each nonzero limb of (a+b)
                // scales it into five consecutive convolution columns.
                let weight := add(tmp, 288)
                evaluate(weight, ch, add(ch, 160), y)
                mstore(weight, xor(mload(weight), x))
                for { let i := 0 } lt(i, 160) { i := add(i, 32) } {
                    let d := xor(mload(add(a, i)), mload(add(b, i)))
                    if d { evaluate(add(tmp, i), add(tmp, i), weight, d) }
                }
                for { let i := 256 } gt(i, 128) { i := sub(i, 32) } {
                    let p := add(tmp, i)
                    mstore(sub(p, 160), xor(mload(sub(p, 160)), mload(p)))
                    mstore(sub(p, 96), xor(mload(sub(p, 96)), mload(p)))
                }
                for { let i := 0 } lt(i, 160) { i := add(i, 32) } {
                    mstore(add(dst, i), xor(mload(add(a, i)), mload(add(tmp, i))))
                }
            }
            function pair(dst, a, b, x) {
                let p := products(x, or(mload(b), shl(128, mload(add(b, 32)))))
                mstore(dst, xor(mload(a), reduce(p)))
                mstore(add(dst, 32), xor(mload(add(a, 32)), reduce(shr(128, p))))
            }
            function evaluate(dst, a, b, x) {
                pair(dst, a, b, x)
                pair(add(dst, 64), add(a, 64), add(b, 64), x)
                mstore(add(dst, 128), xor(mload(add(a, 128)), times(x, mload(add(b, 128)))))
            }
            domain(rows)
            let src := add(segment, 1904)
            for { let i := 0 } lt(i, 257) { i := add(i, 1) } {
                for { let j := 0 } lt(j, 160) { j := add(j, 32) } {
                    mstore(add(at(poly, i), j), le(src))
                    src := add(src, 8)
                }
            }
            let rec := add(tree, 112)
            for { let end := add(rec, mul(count, 544)) } lt(rec, end) { rec := add(rec, 544) } {
                let q := mload(rec)
                if shr(17, q) { revert(0, 0) }
                for { let i := 0 } lt(i, 64) { i := add(i, 1) } {
                    let p := at(work, i)
                    mstore(p, le(add(add(rec, 32), mul(i, 8))))
                    calldatacopy(add(p, 32), calldatasize(), 128)
                }
                for { let r := 0 } lt(r, 6) { r := add(r, 1) } {
                    let n := shr(r, 32)
                    for { let i := 0 } lt(i, n) { i := add(i, 1) } {
                        let j := add(mul(q, n), i)
                        fold(
                            at(work, i),
                            at(work, mul(i, 2)),
                            at(work, add(mul(i, 2), 1)),
                            add(add(answers, 1120), mul(r, 320)),
                            point(rows, r, mul(j, 2)),
                            point(rows, add(r, 1), j)
                        )
                    }
                }
                // Keep the folded value in unused slot 255 during the in-place MLE.
                mcopy(at(work, 255), at(work, 0), 160)
                let input := poly
                for { let r := 0 } lt(r, 8) { r := add(r, 1) } {
                    let x := point(rows, add(6, r), shr(r, q))
                    for { let i := 0 } lt(i, shr(r, 128)) { i := add(i, 1) } {
                        evaluate(at(work, i), at(input, mul(2, i)), at(input, add(mul(2, i), 1)), x)
                    }
                    input := work
                }
                evaluate(at(work, 0), at(work, 0), at(poly, 256), point(rows, 14, shr(8, q)))
                for { let k := 0 } lt(k, 5) { k := add(k, 1) } {
                    if iszero(eq(at(at(work, 0), k), at(at(work, 255), k))) {
                        mstore(0, badFold)
                        mstore(4, q)
                        revert(0, 36)
                    }
                }
            }
        }
    }
}
