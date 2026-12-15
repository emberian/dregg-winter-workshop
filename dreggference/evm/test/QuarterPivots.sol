// SPDX-License-Identifier: AGPL-3.0-or-later
pragma solidity ^0.8.24;

interface IQuarterField {
    function gf64Mul(uint256 a, uint256 b) external view returns (uint256);
    function extMul(uint256[5] calldata a, uint256[5] calldata b) external view returns (uint256[5] memory);
}

/// Check whether Rust's first five candidate columns are independent, so that
/// expanded symbols 5 through 63 are exactly the transmitted ones.
library QuarterPivots {
    IQuarterField private constant F = IQuarterField(address(0xB171));

    function check(uint256 q, uint256[135] memory a) internal view {
        // Inverse leading factors for Subspaces::coset(23, 7). Starting at
        // [1,X,...,X^22], divide by the first entry, drop it, then apply
        // w -> w^2 + w to obtain the next row. GF64 modulus X^64+X^4+X^3+X+1.
        uint256[6] memory norm = [
            uint256(0x7ffffffffffffffb),
            0xc92492492492492f,
            0x3d7af5ebd7af5ebf,
            0x72e5e5cbcb97972b,
            0x7bdef7bdf7bdef7f,
            0xc8f591eb23d647a7
        ];
        uint256[5][5] memory columns;
        for (uint256 k; k < 5; ++k) {
            uint256 x = (1 << 23) | (q << 6) | k;
            uint256[5] memory w;
            uint256 steps = k == 0 ? 6 : 3;
            // A unit symbol at position k follows one branch per fold. The
            // multiplier is h for an odd branch and 1+h for an even branch,
            // with h = twiddle + alpha + beta*y. Thus its constant part
            // before adding alpha and beta*y is always x XOR 1.
            for (uint256 s; s < steps; ++s) {
                uint256 y = F.gf64Mul(F.gf64Mul(x, x) ^ x, norm[s]);
                uint256[5] memory h;
                for (uint256 i; i < 5; ++i) {
                    h[i] = a[35 + 10 * s + i] ^ F.gf64Mul(a[40 + 10 * s + i], y);
                }
                h[0] ^= x ^ 1;
                if (s == 0) {
                    w = h;
                } else if (s < 3) {
                    w = F.extMul(w, h);
                } else {
                    // All five paths coincide here. A nonzero common factor
                    // acts by an invertible linear map on the five limbs.
                    require(h[0] | h[1] | h[2] | h[3] | h[4] != 0, "zero multiplier");
                }
                x = y;
            }
            columns[k] = w;
        }
        // Fraction-free elimination on the transpose. Each pivot scales the
        // remaining rows by a nonzero field element.
        for (uint256 r; r < 5; ++r) {
            uint256 p = r;
            while (p < 5 && columns[p][r] == 0) ++p;
            require(p < 5, "Quarter pivots");
            if (p != r) {
                for (uint256 j = r; j < 5; ++j) {
                    (columns[p][j], columns[r][j]) = (columns[r][j], columns[p][j]);
                }
            }
            for (uint256 i = r + 1; i < 5; ++i) {
                for (uint256 j = r + 1; j < 5; ++j) {
                    columns[i][j] = F.gf64Mul(columns[i][j], columns[r][r]) ^ F.gf64Mul(columns[r][j], columns[i][r]);
                }
            }
        }
    }
}
