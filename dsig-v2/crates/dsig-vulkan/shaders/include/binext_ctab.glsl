// Products by one element `r` of the challenge field E (include/bx_width.glsl) shared by a
// workgroup (a fold challenge, a public point), natural layout (limb c = uint64 word c),
// bit-identical to dsig_binfield::{ext, ext192}.
//
// `d r = sum_c Y^c (d_c r)` and `d_c r` is GF(2)-linear in the limb d_c of GF(2^64): table
// `bxc_tab[i][v] = (v X^(4 i)) r` (16 nibble positions x 16 values x BX_L limbs: 10 KiB at
// GF(2^320), 6 KiB at GF(2^192), reduced field elements) makes `d_c r` the XOR of 16 entries, and
// Horner in Y (Y^5 = Y^2 + 1, or Z^3 = Z + 1) adds the limbs. No carry-less product, no
// reduction, no shifts: 16 BX_L table reads of 8 BX_L bytes a product (80 of 40 B, ~600
// integer ops, at GF(2^320)). The workgroup builds the table once (bxc_build, invocations 0..15 one nibble position
// each, then a barrier) and every invocation reads it.

#include "bx_width.glsl"

shared uint64_t bxc_tab[16u * 16u * BX_LU];

// `x X^k` in GF(2^64), k < 64.
uint64_t bxc_mul_xk(uint64_t x, uint k) {
    if (k == 0u) {
        return x;
    }
    uint64_t hi = x >> (64u - k);
    uint64_t ov = (hi >> 60) ^ (hi >> 61) ^ (hi >> 63);
    return (x << k) ^ hi ^ (hi << 1) ^ (hi << 3) ^ (hi << 4) ^ ov ^ (ov << 1) ^ (ov << 3) ^ (ov << 4);
}

// Build the table of `r` (uniform). Every invocation of the workgroup must call it.
void bxc_build(uint64_t r[BX_L]) {
    uint i = gl_LocalInvocationIndex;
    if (i < 16u) {
        uint64_t b[4][BX_L];
        [[unroll]] for (uint t = 0u; t < 4u; ++t) {
            [[unroll]] for (uint c = 0u; c < BX_LU; ++c) {
                b[t][c] = bxc_mul_xk(r[c], 4u * i + t);
            }
        }
        [[unroll]] for (uint v = 0u; v < 16u; ++v) {
            [[unroll]] for (uint c = 0u; c < BX_LU; ++c) {
                uint64_t e = 0ul;
                [[unroll]] for (uint t = 0u; t < 4u; ++t) {
                    if (((v >> t) & 1u) != 0u) {
                        e ^= b[t][c];
                    }
                }
                bxc_tab[(16u * i + v) * BX_LU + c] = e;
            }
        }
    }
    barrier();
}

// `d r` for the `r` of the last bxc_build.
void bxc_mul(uint64_t d[BX_L], out uint64_t o[BX_L]) {
    [[unroll]] for (uint c = 0u; c < BX_LU; ++c) {
        o[c] = 0ul;
    }
    [[unroll]] for (int l = BX_L - 1; l >= 0; --l) {
        if (l != BX_L - 1) {
            // o Y.
            BX_MUL_Y64(t, o)
        }
        uint dl = uint(d[l]);
        uint dh = uint(d[l] >> 32);
        // Four entries read before they are added (one wait a group, not one a read).
        [[unroll]] for (uint g = 0u; g < 4u; ++g) {
            uint64_t e[4][BX_L];
            [[unroll]] for (uint q = 0u; q < 4u; ++q) {
                uint i = 4u * g + q;
                uint v = bitfieldExtract(i < 8u ? dl : dh, int(4u * (i & 7u)), 4);
                uint base = (16u * i + v) * BX_LU;
                [[unroll]] for (uint c = 0u; c < BX_LU; ++c) {
                    e[q][c] = bxc_tab[base + c];
                }
            }
            [[unroll]] for (uint c = 0u; c < BX_LU; ++c) {
                o[c] ^= e[0][c] ^ e[1][c] ^ e[2][c] ^ e[3][c];
            }
        }
    }
}
