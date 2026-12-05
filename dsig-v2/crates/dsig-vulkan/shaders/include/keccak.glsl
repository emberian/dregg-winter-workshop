// Keccak-p[1600] round, lane layout A[x + 5y], matching dsig_field::keccak::round.

const uint64_t KECCAK_RC[24] = uint64_t[24](
    0x0000000000000001ul, 0x0000000000008082ul, 0x800000000000808Aul, 0x8000000080008000ul,
    0x000000000000808Bul, 0x0000000080000001ul, 0x8000000080008081ul, 0x8000000000008009ul,
    0x000000000000008Aul, 0x0000000000000088ul, 0x0000000080008009ul, 0x000000008000000Aul,
    0x000000008000808Bul, 0x800000000000008Bul, 0x8000000000008089ul, 0x8000000000008003ul,
    0x8000000000008002ul, 0x8000000000000080ul, 0x000000000000800Aul, 0x800000008000000Aul,
    0x8000000080008081ul, 0x8000000000008080ul, 0x0000000080000001ul, 0x8000000080008008ul
);

// RHO[x + 5y]: rotation of lane (x, y).
const uint KECCAK_RHO[25] = uint[25](
    0u, 1u, 62u, 28u, 27u, 36u, 44u, 6u, 55u, 20u, 3u, 10u, 43u, 25u, 39u,
    41u, 45u, 15u, 21u, 8u, 18u, 2u, 61u, 56u, 14u
);

uint64_t rotl64(uint64_t x, uint r) {
    return r == 0u ? x : ((x << r) | (x >> (64u - r)));
}

void keccak_round(inout uint64_t a[25], uint64_t rc) {
    uint64_t c[5];
    [[unroll]] for (uint x = 0u; x < 5u; ++x) {
        c[x] = a[x] ^ a[x + 5u] ^ a[x + 10u] ^ a[x + 15u] ^ a[x + 20u];
    }
    [[unroll]] for (uint x = 0u; x < 5u; ++x) {
        uint64_t d = c[(x + 4u) % 5u] ^ rotl64(c[(x + 1u) % 5u], 1u);
        [[unroll]] for (uint y = 0u; y < 5u; ++y) {
            a[x + 5u * y] ^= d;
        }
    }
    uint64_t b[25];
    [[unroll]] for (uint i = 0u; i < 25u; ++i) {
        uint x = i % 5u;
        uint y = i / 5u;
        uint src = (x + 3u * y) % 5u + 5u * x;
        b[i] = rotl64(a[src], KECCAK_RHO[src]);
    }
    [[unroll]] for (uint y = 0u; y < 5u; ++y) {
        [[unroll]] for (uint x = 0u; x < 5u; ++x) {
            a[x + 5u * y] = b[x + 5u * y] ^ ((~b[(x + 1u) % 5u + 5u * y]) & b[(x + 2u) % 5u + 5u * y]);
        }
    }
    a[0] ^= rc;
}

// Keccak-p[1600, rounds]: the last `rounds` rounds of Keccak-f[1600].
void keccak_p(inout uint64_t a[25], uint rounds) {
    for (uint r = 24u - rounds; r < 24u; ++r) {
        keccak_round(a, KECCAK_RC[r]);
    }
}
