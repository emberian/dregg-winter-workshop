// SPDX-License-Identifier: Apache-2.0 OR MIT
// Verilator C++17 differential testbench for:
//   1. `p61_wire_reducer`: 100,000+ random + adversarial corner 122-bit inputs
//      (`0`, `p61-1`, `(p61-1)^2`, `2^122 - 1`, powers of 2, high-D / carry-chain boundaries)
//      checked bit-for-bit against `__uint128_t` `(x % P61)`.
//   2. `p61_systolic_pe`: 128-deep lazy MAC accumulation bursts (stationary mode) AND
//      streaming West->East systolic partial-sum chains checked against `__uint128_t`.

#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>

#include "verilated.h"
#include "Vp61_wire_reducer.h"
#include "Vp61_systolic_pe.h"

static constexpr uint64_t P61 = (1ULL << 61) - (1ULL << 54) + 1ULL; // 0x1fc0000000000001

struct SplitMix64 {
    uint64_t state;
    explicit SplitMix64(uint64_t seed) : state(seed) {}
    uint64_t next() {
        uint64_t z = (state += 0x9e3779b97f4a7c15ULL);
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        return z ^ (z >> 31);
    }
    __uint128_t next_u122() {
        __uint128_t lo = next();
        __uint128_t hi = next() & ((1ULL << 58) - 1ULL);
        return (hi << 64) | lo;
    }
};

static void set_u122(VlWide<4>& port, __uint128_t val) {
    port[0] = static_cast<uint32_t>(val & 0xFFFFFFFFULL);
    port[1] = static_cast<uint32_t>((val >> 32) & 0xFFFFFFFFULL);
    port[2] = static_cast<uint32_t>((val >> 64) & 0xFFFFFFFFULL);
    port[3] = static_cast<uint32_t>((val >> 96) & 0x03FFFFFFULL);
}

static void tick_pe(Vp61_systolic_pe* pe) {
    pe->clk = 0;
    pe->eval();
    pe->clk = 1;
    pe->eval();
}

int main(int argc, char** argv) {
    Verilated::commandArgs(argc, argv);

    // =========================================================================
    // Part A: Differential verification of `p61_wire_reducer` (100,000+ vectors)
    // =========================================================================
    Vp61_wire_reducer* red = new Vp61_wire_reducer;
    std::vector<__uint128_t> corners;
    const __uint128_t max_u122 = ((static_cast<__uint128_t>(1) << 122) - 1);
    const __uint128_t p61_128  = static_cast<__uint128_t>(P61);
    const __uint128_t p61_sq   = (p61_128 - 1) * (p61_128 - 1);

    // Fundamental boundary points
    corners.push_back(0);
    corners.push_back(1);
    corners.push_back(p61_128 - 1);
    corners.push_back(p61_128);
    corners.push_back(p61_128 + 1);
    corners.push_back(2 * p61_128 - 1);
    corners.push_back(2 * p61_128);

    // Neighborhoods around (p61 - 1)^2 and 2^122 - 1 and x_lo = 0 max-D stress
    for (uint64_t d = 0; d < 2048; ++d) {
        corners.push_back(p61_sq - d);
        corners.push_back(p61_sq + d);
        corners.push_back(max_u122 - d);
        // Adversarial minimum raw_z stress: x_lo = 0, x_hi near 2^61 - 1
        __uint128_t hi_stress = ((1ULL << 61) - 1ULL - d);
        corners.push_back(hi_stress << 61);
    }

    // All powers of 2 and Mersenne-like carry-chain boundaries in [0, 122)
    for (int k = 0; k < 122; ++k) {
        __uint128_t bit = static_cast<__uint128_t>(1) << k;
        corners.push_back(bit);
        corners.push_back(bit - 1);
        if (bit + 1 <= max_u122) corners.push_back(bit + 1);
    }

    // Base-127 carry-chain boundaries on s0 (s0 near 126, 127, 128, 253, 254, 255, ..., 1047)
    SplitMix64 rng(0x20261128503631ULL);
    for (int s0_target = 0; s0_target <= 1047; ++s0_target) {
        int rem = s0_target;
        __uint128_t x_hi = 0;
        for (int j = 0; j < 9; ++j) {
            int cap = (j == 8) ? 31 : 127;
            int u = (rem > cap) ? cap : rem;
            rem -= u;
            x_hi |= (static_cast<__uint128_t>(u) << (7 * j));
        }
        corners.push_back(x_hi << 61);
        corners.push_back((x_hi << 61) | ((1ULL << 61) - 1ULL));
    }

    uint64_t total_reducer_checks = 0;
    for (__uint128_t x : corners) {
        x &= max_u122;
        set_u122(red->x, x);
        red->eval();
        uint64_t got = red->y;
        uint64_t exp = static_cast<uint64_t>(x % p61_128);
        if (got != exp) {
            std::fprintf(stderr,
                "FAIL p61_wire_reducer corner: x=0x%016llx_%016llx got=0x%016llx exp=0x%016llx\n",
                static_cast<unsigned long long>(x >> 64),
                static_cast<unsigned long long>(x),
                static_cast<unsigned long long>(got),
                static_cast<unsigned long long>(exp));
            return 1;
        }
        ++total_reducer_checks;
    }

    // 100,000 random 122-bit vectors (half uniform [0, 2^122), half a*b in [0, p61^2))
    for (int i = 0; i < 100000; ++i) {
        __uint128_t x;
        if ((i & 1) == 0) {
            x = rng.next_u122();
        } else {
            uint64_t a = rng.next() % P61;
            uint64_t b = rng.next() % P61;
            x = static_cast<__uint128_t>(a) * static_cast<__uint128_t>(b);
        }
        set_u122(red->x, x);
        red->eval();
        uint64_t got = red->y;
        uint64_t exp = static_cast<uint64_t>(x % p61_128);
        if (got != exp) {
            std::fprintf(stderr,
                "FAIL p61_wire_reducer rand[%d]: x=0x%016llx_%016llx got=0x%016llx exp=0x%016llx\n",
                i,
                static_cast<unsigned long long>(x >> 64),
                static_cast<unsigned long long>(x),
                static_cast<unsigned long long>(got),
                static_cast<unsigned long long>(exp));
            return 1;
        }
        ++total_reducer_checks;
    }
    delete red;

    // =========================================================================
    // Part B: Differential verification of `p61_systolic_pe` (128-MAC lazy chains)
    // =========================================================================
    Vp61_systolic_pe* pe = new Vp61_systolic_pe;
    pe->rst_n = 0;
    pe->a_n_in = 0;
    pe->b_n_in = 0;
    pe->b_load_n_in = 0;
    pe->valid_n_in = 0;
    pe->acc_clear_n_in = 0;
    pe->chain_mode_n_in = 0;
    pe->psum_w_in[0] = 0;
    pe->psum_w_in[1] = 0;
    pe->psum_w_in[2] = 0;
    tick_pe(pe);
    tick_pe(pe);
    pe->rst_n = 1;

    uint64_t total_mac_ops = 0;
    // Run 65 independent stationary MAC bursts: lengths 1..128 PLUS burst 64 of length K = 512
    // at max norm `(p61 - 1)^2` to verify hardware guard-band saturation pre-fold beyond 128 MACs!
    for (int burst = 0; burst < 65; ++burst) {
        int len = (burst == 64) ? 512 : ((burst <= 1) ? 128 : (1 + (burst * 2) % 128));
        uint64_t w_b = (burst == 0 || burst == 64) ? (P61 - 1ULL) : (rng.next() % P61);

        // Load stationary weight B (1 clock) and clear accumulator
        pe->b_n_in = w_b;
        pe->b_load_n_in = 1;
        pe->valid_n_in = 0;
        pe->acc_clear_n_in = 1;
        pe->chain_mode_n_in = 0;
        tick_pe(pe);
        pe->b_load_n_in = 0;
        pe->acc_clear_n_in = 0;
        // Flush clear through 3-stage pipeline
        tick_pe(pe);
        tick_pe(pe);

        __uint128_t ref_acc = 0;
        for (int step = 0; step < len; ++step) {
            uint64_t a_val = (burst == 0 || burst == 64) ? (P61 - 1ULL)
                           : ((burst == 1) ? ((step & 1) ? (P61 - 1ULL) : 1ULL)
                                           : (rng.next() % P61));
            pe->a_n_in = a_val;
            pe->valid_n_in = 1;
            tick_pe(pe);

            __uint128_t prod = (static_cast<__uint128_t>(a_val) * static_cast<__uint128_t>(w_b)) % p61_128;
            ref_acc = (ref_acc + prod) % p61_128;
            ++total_mac_ops;
        }
        pe->valid_n_in = 0;
        pe->a_n_in = 0;
        // Drain 2 remaining pipeline stages into Stage-3 accumulator
        tick_pe(pe);
        tick_pe(pe);

        uint64_t got_canon = pe->canon_acc_out;
        uint64_t exp_canon = static_cast<uint64_t>(ref_acc % p61_128);
        if (got_canon != exp_canon) {
            std::fprintf(stderr,
                "FAIL p61_systolic_pe burst=%d len=%d: got=0x%016llx exp=0x%016llx\n",
                burst, len,
                static_cast<unsigned long long>(got_canon),
                static_cast<unsigned long long>(exp_canon));
            return 1;
        }
    }

    // Also test West->East systolic chaining (`chain_mode_n_in = 1`) with 68-bit incoming lazy psums
    pe->b_n_in = rng.next() % P61;
    uint64_t chain_b = pe->b_n_in;
    pe->b_load_n_in = 1;
    tick_pe(pe);
    pe->b_load_n_in = 0;

    std::vector<uint64_t> expected_pipe;
    for (int i = 0; i < 1000; ++i) {
        uint64_t a_val = rng.next() % P61;
        // Include saturated ovf == 127 incoming W->E psums (`(127 << 61) | ...`) to test guard pre-fold!
        __uint128_t w_psum = (i % 8 == 0)
                           ? ((static_cast<__uint128_t>(127) << 61) | ((1ULL << 61) - 1ULL))
                           : (static_cast<__uint128_t>(i % 127) * static_cast<__uint128_t>(P61 - 1ULL)
                              + (rng.next() % P61));
        pe->a_n_in = a_val;
        pe->valid_n_in = 1;
        pe->chain_mode_n_in = 1;
        pe->psum_w_in[0] = static_cast<uint32_t>(w_psum & 0xFFFFFFFFULL);
        pe->psum_w_in[1] = static_cast<uint32_t>((w_psum >> 32) & 0xFFFFFFFFULL);
        pe->psum_w_in[2] = static_cast<uint32_t>((w_psum >> 64) & 0xFU);

        uint64_t exp = static_cast<uint64_t>(
            (w_psum + (static_cast<__uint128_t>(a_val) * static_cast<__uint128_t>(chain_b)) % p61_128) % p61_128
        );
        expected_pipe.push_back(exp);
        tick_pe(pe);

        if (i >= 2) {
            uint64_t got = pe->canon_acc_out;
            uint64_t want = expected_pipe[i - 2];
            if (got != want) {
                std::fprintf(stderr,
                    "FAIL p61_systolic_pe chain[%d]: got=0x%016llx want=0x%016llx\n",
                    i,
                    static_cast<unsigned long long>(got),
                    static_cast<unsigned long long>(want));
                return 1;
            }
        }
    }
    delete pe;

    std::printf(
        "PASS Verilator differential cosim: %llu p61_wire_reducer 122b vectors + "
        "%llu stationary lazy-MAC ops + 1,000 W->E 68b systolic chain beats (0 mismatches)!\n",
        static_cast<unsigned long long>(total_reducer_checks),
        static_cast<unsigned long long>(total_mac_ops));
    return 0;
}
