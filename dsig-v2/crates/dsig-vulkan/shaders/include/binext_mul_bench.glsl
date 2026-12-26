// Body of the GF(2^320) product throughput kernels (binext_mul_bench_*.comp). The including file
// defines the product under test, for modes 0 and 1:
//   BENCH_MUL(al, ah, bl, bh, ol, oh)          reduced product of a, b
//   BENCH_ACC_DECL                              declares the lazy accumulator `acc`
//   BENCH_MUL_ACC(al, ah, bl, bh)               acc += a b, unreduced
//   BENCH_ACC_REDUCE(ol, oh)                    reduce acc into (ol, oh)
// BENCH_NATURAL: the product takes one element per invocation (no transposes).
// Element e = 32 subgroup + lane. Mode 0: out[e] = a[e] b[e]^reps (a chain of reduced products).
// Mode 1: out[e] = sum_{k < reps} a_k[e] b[e], a_k = a with the low 32 bits of limb 0 complemented
// when bit (e mod 32) of k is set (products added unreduced, reduced once). Mode 2:
// out[e] = a[e] r^reps for r = b[0], shared by every invocation (BENCH_SHARED_CHAIN(al, ah, rl, rh,
// reps) replaces (al, ah) by a r^reps for natural-layout r). A mode whose macros a kernel leaves
// undefined returns `a` unchanged (field_bench.rs refuses it on the host).

layout(local_size_x = 64, local_size_y = 1, local_size_z = 1) in;

layout(std430, set = 0, binding = 0) readonly buffer BufA { uint a_w[]; };
layout(std430, set = 0, binding = 1) readonly buffer BufB { uint b_w[]; };
layout(std430, set = 0, binding = 2) writeonly buffer BufOut { uint o_w[]; };

layout(push_constant) uniform Push {
    uint reps;
    uint mode;
    layout(offset = 32) uint dispatchGroups;
} pc;

#include "dispatch.glsl"

void main() {
    if (dsigGroupID() >= pc.dispatchGroups) return;
#ifdef BENCH_NATURAL
    uint e = dsigGlobalX();
#else
    // In mode 1 the bit of k for e is selected by the lane in the bit transpose.
    uint e = dsigGroupID() * gl_WorkGroupSize.x + gl_SubgroupID * 32u + gl_SubgroupInvocationID;
#endif
    uint al[5], ah[5], bl[5], bh[5], ol[5], oh[5];
    [[unroll]] for (uint c = 0u; c < 5u; ++c) {
        al[c] = a_w[10u * e + 2u * c];
        ah[c] = a_w[10u * e + 2u * c + 1u];
        bl[c] = b_w[10u * e + 2u * c];
        bh[c] = b_w[10u * e + 2u * c + 1u];
    }
#ifndef BENCH_NATURAL
    bs_transpose_binext(al, ah);
    bs_transpose_binext(bl, bh);
#endif
#ifdef BENCH_MUL
    if (pc.mode == 0u) {
        for (uint r = 0u; r < pc.reps; ++r) {
            BENCH_MUL(al, ah, bl, bh, ol, oh);
            [[unroll]] for (uint c = 0u; c < 5u; ++c) {
                al[c] = ol[c];
                ah[c] = oh[c];
            }
        }
    } else if (pc.mode == 1u) {
        BENCH_ACC_DECL;
        for (uint k = 0u; k < pc.reps; ++k) {
            uint kl[5];
            [[unroll]] for (uint c = 0u; c < 5u; ++c) {
                kl[c] = al[c];
            }
#ifdef BENCH_NATURAL
            kl[0] ^= 0u - ((k >> (e & 31u)) & 1u);
#else
            kl[0] ^= k;
#endif
            BENCH_MUL_ACC(kl, ah, bl, bh);
        }
        BENCH_ACC_REDUCE(al, ah);
    }
#endif
#ifdef BENCH_SHARED_CHAIN
    if (pc.mode == 2u) {
        uint rl[5], rh[5];
        [[unroll]] for (uint c = 0u; c < 5u; ++c) {
            rl[c] = b_w[2u * c];
            rh[c] = b_w[2u * c + 1u];
        }
        BENCH_SHARED_CHAIN(al, ah, rl, rh, pc.reps);
    }
#endif
#ifndef BENCH_NATURAL
    bs_transpose_binext(al, ah);
#endif
    [[unroll]] for (uint c = 0u; c < 5u; ++c) {
        o_w[10u * e + 2u * c] = al[c];
        o_w[10u * e + 2u * c + 1u] = ah[c];
    }
}
