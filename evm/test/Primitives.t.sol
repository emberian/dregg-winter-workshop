// SPDX-License-Identifier: MIT OR Apache-2.0
pragma solidity ^0.8.30;

import {BinField} from "../src/BinField.sol";
import {KeccakP12} from "../src/KeccakP12.sol";
import {Vectors} from "./Vectors.sol";

/// The EVM implementations against the Rust verifier's own arithmetic (`Vectors.sol`), and the
/// gas each operation costs. Run `forge test -vv` to see the measurements.
contract PrimitivesTest {
    event log_named_uint(string key, uint256 val);

    function testSpreadRoundTrips() public pure {
        uint256[4] memory xs = [uint256(0), type(uint64).max, 0x8000000000000001, 0x0123456789abcdef];
        for (uint256 i = 0; i < 4; i++) {
            uint256 s = BinField.spread(xs[i]);
            require(s & ~BinField.ONES == 0, "spread sets other bits");
            require(BinField.unspread(s) == xs[i], "unspread");
        }
        require(BinField.spread(1 << 63) == 1 << 252, "top coefficient");
    }

    function testBaseFieldProductsMatchRust() public pure {
        for (uint256 i = 0; i < Vectors.BASE_CASES; i++) {
            uint64[3] memory v = Vectors.base(i);
            uint256 got = BinField.unspread(BinField.mul64(BinField.spread(v[0]), BinField.spread(v[1])));
            require(got == v[2], "GF(2^64) product");
        }
    }

    function load(uint64[15] memory v, uint256 at) internal pure returns (uint256[5] memory e) {
        for (uint256 k = 0; k < 5; k++) {
            e[k] = BinField.spread(v[at + k]);
        }
    }

    function ptr(uint256[5] memory e) internal pure returns (uint256 p) {
        assembly ("memory-safe") {
            p := e
        }
    }

    function testExtensionProductsMatchRust() public pure {
        for (uint256 i = 0; i < Vectors.EXT_CASES; i++) {
            uint64[15] memory v = Vectors.ext(i);
            uint256[5] memory a = load(v, 0);
            uint256[5] memory b = load(v, 5);
            uint256[5] memory c;
            BinField.mulExt(ptr(c), ptr(a), ptr(b));
            for (uint256 k = 0; k < 5; k++) {
                require(BinField.unspread(c[k]) == v[10 + k], "GF(2^320) product");
            }
            // In place, and commutative.
            BinField.mulExt(ptr(b), ptr(b), ptr(a));
            for (uint256 k = 0; k < 5; k++) {
                require(b[k] == c[k], "aliased product");
            }
        }
    }

    /// The tooth of the product test: a reduction that forgets the second fold agrees on small
    /// operands and differs on the first vector, whose operands have every coefficient set.
    function testProductVectorsReachTheSecondFold() public pure {
        uint64[3] memory v = Vectors.base(0);
        (uint256 hi, uint256 lo) = BinField.clmul(BinField.spread(v[0]), BinField.spread(v[1]));
        uint256 oneFold = lo ^ hi ^ (hi << 4) ^ (hi << 12) ^ (hi << 16);
        require(BinField.unspread(oneFold) != v[2], "the vector does not exercise the second fold");
        require(BinField.unspread(BinField.reduce(hi, lo)) == v[2], "reduce");
    }

    /// The MULFIELD draft's test cases (leanEthereum/leanPCS, `eip-draft-mulfield.md`): an
    /// element is `a0 | a1 << 64`.
    function testGf128ProductsMatchTheMulfieldDraft() public pure {
        uint256[3][5] memory cases = [
            [uint256(0x8000000000000000), 0x2, 0x1b],
            [uint256(0x10000000000000000), 0x10000000000000000, 0x20000000000000001],
            [uint256(0x10000000000000000), 0x20000000000000001, 0x50000000000000002],
            [uint256(0x0123456789abcdef1122334455667788), 0xfedcba98765432108877665544332211, 0x6bfe016ed9bc44d6f9b43e74ddd05cd0],
            [uint256(0x0123456789abcdef1122334455667788), 0x4e2d41e3694f04a51009195a7455a396, 0x1]
        ];
        for (uint256 i = 0; i < 5; i++) {
            (uint256 c0, uint256 c1) = BinField.mul128(
                BinField.spread(cases[i][0]), BinField.spread(cases[i][0] >> 64), BinField.spread(cases[i][1]), BinField.spread(cases[i][1] >> 64)
            );
            require(BinField.unspread(c0) | BinField.unspread(c1) << 64 == cases[i][2], "GF(2^128) product");
        }
    }

    function testPermutationMatchesRust() public pure {
        (uint64[25] memory input, uint64[25] memory output) = Vectors.permutation();
        uint256[25] memory s;
        uint256[30] memory tmp;
        for (uint256 i = 0; i < 25; i++) {
            s[i] = input[i];
        }
        uint256 sp;
        uint256 tp;
        assembly ("memory-safe") {
            sp := s
            tp := tmp
        }
        KeccakP12.permute(sp, tp);
        for (uint256 i = 0; i < 25; i++) {
            require(s[i] == output[i], "Keccak-p[1600, 12]");
        }
    }

    function testNodeHashMatchesRust() public pure {
        (bytes memory left, bytes memory right, bytes memory digest) = Vectors.node();
        uint256 lp;
        uint256 rp;
        bytes32 e0;
        bytes32 e1;
        assembly ("memory-safe") {
            lp := add(left, 32)
            rp := add(right, 32)
            e0 := mload(add(digest, 32))
            e1 := and(mload(add(digest, 64)), shl(112, not(0)))
        }
        (bytes32 d0, bytes32 d1) = KeccakP12.hashNode(lp, rp);
        require(d0 == e0 && d1 == e1, "Merkle node");
        // The children are not interchangeable.
        (bytes32 s0,) = KeccakP12.hashNode(rp, lp);
        require(s0 != e0, "node hash ignores the order of its children");
    }

    /// Gas per operation, averaged over a loop whose own overhead is measured and subtracted.
    function testGas() public {
        uint256 n = 64;
        uint64[15] memory v = Vectors.ext(2);
        uint256[5] memory a = load(v, 0);
        uint256[5] memory b = load(v, 5);
        uint256[5] memory c;
        uint256 g = gasleft();
        for (uint256 i = 0; i < n; i++) {
            a[0] ^= i;
        }
        uint256 overhead = g - gasleft();

        g = gasleft();
        for (uint256 i = 0; i < n; i++) {
            a[0] ^= i;
            BinField.mulExt(ptr(c), ptr(a), ptr(b));
        }
        emit log_named_uint("gas per GF(2^320) multiplication", (g - gasleft() - overhead) / n);

        uint256 x = a[1];
        uint256 y = b[1];
        g = gasleft();
        for (uint256 i = 0; i < n; i++) {
            a[0] ^= i;
            x = BinField.mul64(x, y);
        }
        emit log_named_uint("gas per GF(2^64) multiplication", (g - gasleft() - overhead) / n);

        uint256 z = a[2];
        g = gasleft();
        for (uint256 i = 0; i < n; i++) {
            a[0] ^= i;
            (x, z) = BinField.mul128(x, z, y, b[2]);
        }
        emit log_named_uint("gas per GF(2^128) multiplication (the reference's field; the proposed MULFIELD opcode: 10)", (g - gasleft() - overhead) / n);

        g = gasleft();
        for (uint256 i = 0; i < n; i++) {
            a[0] ^= i;
            x = BinField.spread(x >> 3 | i);
        }
        emit log_named_uint("gas per spread of one 64-bit limb", (g - gasleft() - overhead) / n);

        (bytes memory left, bytes memory right,) = Vectors.node();
        uint256 lp;
        uint256 rp;
        assembly ("memory-safe") {
            lp := add(left, 32)
            rp := add(right, 32)
        }
        bytes32 d;
        n = 8;
        g = gasleft();
        for (uint256 i = 0; i < n; i++) {
            (d,) = KeccakP12.hashNode(lp, rp);
        }
        emit log_named_uint("gas per TurboSHAKE256 Merkle node (one Keccak-p[1600,12])", (g - gasleft()) / n);

        // What the same node costs when the hash is the EVM's own: KECCAK256 of two 32-byte children.
        bytes32 h = d;
        n = 64;
        g = gasleft();
        for (uint256 i = 0; i < n; i++) {
            a[0] ^= i;
            assembly ("memory-safe") {
                mstore(0x00, h)
                mstore(0x20, h)
                h := keccak256(0x00, 0x40)
            }
        }
        emit log_named_uint("gas per KECCAK256 Merkle node (the opcode, 64 bytes)", (g - gasleft() - overhead) / n);
        require(h != 0 && c[0] | c[1] | c[2] | c[3] | c[4] != 0);
    }
}
