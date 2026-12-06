// SPDX-License-Identifier: Apache-2.0 OR MIT
// 64 x 64 -> 128-bit products for the stream/*.comp kernels, from 32-bit umulExtended.
#extension GL_ARB_gpu_shader_int64 : require

// High word of a b.
uint64_t mulhi64(uint64_t a, uint64_t b) {
    uint a0 = uint(a), a1 = uint(a >> 32), b0 = uint(b), b1 = uint(b >> 32);
    uint l00, h00, l01, h01, l10, h10, l11, h11;
    umulExtended(a0, b0, h00, l00);
    umulExtended(a0, b1, h01, l01);
    umulExtended(a1, b0, h10, l10);
    umulExtended(a1, b1, h11, l11);
    uint64_t cross = uint64_t(h00) + uint64_t(l01) + uint64_t(l10);
    return ((uint64_t(h11) << 32) | uint64_t(l11)) + uint64_t(h01) + uint64_t(h10) + (cross >> 32);
}

// hi 2^64 + lo = a b.
void mul128(uint64_t a, uint64_t b, out uint64_t hi, out uint64_t lo) {
    uint a0 = uint(a), a1 = uint(a >> 32), b0 = uint(b), b1 = uint(b >> 32);
    uint l00, h00, l01, h01, l10, h10, l11, h11;
    umulExtended(a0, b0, h00, l00);
    umulExtended(a0, b1, h01, l01);
    umulExtended(a1, b0, h10, l10);
    umulExtended(a1, b1, h11, l11);
    uint64_t cross = uint64_t(h00) + uint64_t(l01) + uint64_t(l10);
    lo = (cross << 32) | uint64_t(l00);
    hi = ((uint64_t(h11) << 32) | uint64_t(l11)) + uint64_t(h01) + uint64_t(h10) + (cross >> 32);
}
