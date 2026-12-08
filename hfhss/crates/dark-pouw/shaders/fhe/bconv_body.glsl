// SPDX-License-Identifier: Apache-2.0 OR MIT
// Body of bconv.comp (64-bit words) and bconv_i8.comp (BCONV_I8: byte-sliced packed int8 dot products): the
// fast RNS basis conversion with a centred lift of `rns_bconv.rs`, one point per invocation,
//   c'_i = (x_i qhat_i^{-1} + h_i) mod q_i          (in [0, q_i), so c_i = c'_i - h_i is the centred lift)
//   y_j  = redc(sum_i c'_i M'_ij) - H_j mod p_j     (M'_ij = M_ij 2^64 mod p_j; primes below 2^55, so the sum is
//                                                    below alpha 2^55 p_j <= p_j 2^61 for alpha <= 64)
// x is alpha limbs of npts words, limb-major; y is beta limbs. Table `t` (u64): per source prime (q, -q^{-1},
// qhat^{-1} 2^64 mod q, h) from 0, per target prime (p, -p^{-1}, H) from 4 alpha, M' as [j][i] after that.
// The int8 form keeps each c'_i as 7 bytes and the contraction over i as 13 diagonal u32 sums
//   D_d = sum_{u+v=d} sum_i byte_u(c'_i) byte_v(M'_ij),   sum_i c'_i M'_ij = sum_d 2^(8d) D_d,
// four i per packed dot product (7 alpha 255^2 < 2^32 for alpha <= 64); `tb` holds M' bytes as [j][v][i/4].
// The c' words of an invocation live in workgroup memory, each invocation's own slots only (no sharing, no
// barrier).
#extension GL_EXT_control_flow_attributes : require

#define MAXA 64u
layout(local_size_x = 64) in;
layout(set = 0, binding = 0) readonly buffer X { uint64_t x[]; };
layout(set = 0, binding = 1) writeonly buffer Y { uint64_t y[]; };
layout(set = 0, binding = 2) readonly buffer T { uint64_t t[]; };
layout(set = 0, binding = 3) readonly buffer TB { uint tb[]; };
layout(push_constant) uniform Push {
    uint npts;
    uint alpha;
    uint beta;
    uint gx;
} pc;

#ifdef BCONV_I8
// [invocation][byte][i/4]
shared uint sc[64u * 7u * (MAXA / 4u)];
#else
// [i][invocation]
shared uint64_t sc[MAXA * 64u];
#endif

void main() {
    uint tid = gl_LocalInvocationID.x;
    uint g = (gl_WorkGroupID.y * pc.gx + gl_WorkGroupID.x) * 64u + tid;
    bool valid = g < pc.npts;
    uint A = pc.alpha, B = pc.beta, A4 = (A + 3u) >> 2;
    uint tj = 4u * A, tm = 4u * A + 3u * B;
#ifdef BCONV_I8
    for (uint k = 0u; k < A4; k++) {
        [[unroll]] for (uint u = 0u; u < 7u; u++) {
            sc[(tid * 7u + u) * (MAXA / 4u) + k] = 0u;
        }
    }
#endif
    for (uint i = 0u; i < A; i++) {
        uint64_t qi = t[4u * i], mui = t[4u * i + 1u];
        uint64_t xv = valid ? x[i * pc.npts + g] : 0ul;
        uint64_t c = addmod(montmul(xv, t[4u * i + 2u], qi, mui), t[4u * i + 3u], qi);
#ifdef BCONV_I8
        uint k = i >> 2, sh = 8u * (i & 3u);
        [[unroll]] for (uint u = 0u; u < 7u; u++) {
            sc[(tid * 7u + u) * (MAXA / 4u) + k] |= uint((c >> (8u * u)) & 0xFFul) << sh;
        }
#else
        sc[i * 64u + tid] = c;
#endif
    }
    for (uint j = 0u; j < B; j++) {
        uint64_t pj = t[tj + 3u * j], muj = t[tj + 3u * j + 1u];
        uint64_t hi = 0ul, lo = 0ul;
#ifdef BCONV_I8
        uint dacc[13];
        [[unroll]] for (uint d = 0u; d < 13u; d++) {
            dacc[d] = 0u;
        }
        for (uint k = 0u; k < A4; k++) {
            uint a[7], b[7];
            [[unroll]] for (uint u = 0u; u < 7u; u++) {
                a[u] = sc[(tid * 7u + u) * (MAXA / 4u) + k];
                b[u] = tb[(j * 7u + u) * A4 + k];
            }
            [[unroll]] for (uint u = 0u; u < 7u; u++) {
                [[unroll]] for (uint v = 0u; v < 7u; v++) {
                    dacc[u + v] = dotPacked4x8AccSatEXT(a[u], b[v], dacc[u + v]);
                }
            }
        }
        [[unroll]] for (uint d = 0u; d < 13u; d++) {
            uint64_t dv = uint64_t(dacc[d]);
            uint sh = 8u * d;
            if (sh < 64u) {
                uint64_t s = dv << sh;
                lo += s;
                hi += (sh == 0u ? 0ul : dv >> (64u - sh)) + (lo < s ? 1ul : 0ul);
            } else {
                hi += dv << (sh - 64u);
            }
        }
#else
        for (uint i = 0u; i < A; i++) {
            mac128(hi, lo, sc[i * 64u + tid], t[tm + j * A + i]);
        }
#endif
        uint64_t r = submod(redc(hi, lo, pj, muj), t[tj + 3u * j + 2u], pj);
        if (valid) {
            y[j * pc.npts + g] = r;
        }
    }
}
