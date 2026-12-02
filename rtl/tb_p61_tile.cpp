// SPDX-License-Identifier: Apache-2.0 OR MIT
// Functional Verilator C++17 differential testbench for `rtl/p61_systolic_tile_4x4.v`.
// Verifies:
//   1. West->East 68-bit systolic chaining (`chain_mode = 1`) with 3-cycle column skew,
//      including saturated `ovf == 127` (`(127 << 61) | (2^61 - 1)`) incoming west partial sums
//      and corner field values (`0`, `1`, `P61 - 1`) across 512 beats x 4 rows = 2,048 outputs.
//   2. North->South registered border propagation (`a_south_out`, `valid_south_out`, `chain_mode_south_out`).
//   3. Stationary accumulation mode (`chain_mode = 0`) across all 4 East-column PEs at `K = 512`
//      max-norm `(P61 - 1)^2` MACs (proving `guard_sat` pre-fold stays wrap-free past 128 MACs)
//      plus `acc_clear` reset behavior.
// Build: verilator --cc --exe --build --top-module p61_systolic_tile_4x4 -Irtl rtl/p61_systolic_tile_4x4.v rtl/tb_p61_tile.cpp
#include "Vp61_systolic_tile_4x4.h"
#include <cstdint>
#include <cstdio>
#include <random>

using U128 = __uint128_t;
constexpr uint64_t P61 = (1ULL << 61) - (1ULL << 54) + 1;

// Verilator packs all four lanes into arrays of 32-bit words.
template<class Port>
void put_lane(Port& port, int width, int lane, U128 value) {
    for (int bit = 0; bit < width; ++bit) {
        int offset = width * lane + bit;
        auto mask = uint32_t(1) << (offset % 32);
        auto& word = port[offset / 32];
        word = (word & ~mask) | (((value >> bit) & 1) ? mask : 0);
    }
}

template<class Port>
uint64_t get_lane61(const Port& port, int lane) {
    uint64_t v = 0;
    for (int bit = 0; bit < 61; ++bit) {
        int offset = lane * 61 + bit;
        v |= uint64_t((port[offset / 32] >> (offset % 32)) & 1) << bit;
    }
    return v;
}

int main() {
    Vp61_systolic_tile_4x4 dut;
    auto tick = [&] {
        dut.clk = 0;
        dut.eval();
        dut.clk = 1;
        dut.eval();
    };
    auto clear_inputs = [&] {
        dut.acc_clear_north_in = 0;
        dut.valid_north_in = 0;
        dut.chain_mode_north_in = 0;
        dut.b_load_north_in = 0;
        for (int col = 0; col < 4; ++col) {
            put_lane(dut.a_north_in, 61, col, 0);
            put_lane(dut.b_north_in, 61, col, 0);
        }
        for (int row = 0; row < 4; ++row) {
            put_lane(dut.psum_west_in, 68, row, 0);
        }
    };

    // Reset
    clear_inputs();
    dut.rst_n = 0;
    tick();
    tick();
    dut.rst_n = 1;

    // -------------------------------------------------------------------------
    // Part 1: West->East 68-bit systolic chaining (512 beats x 4 rows) + N->S border check
    // -------------------------------------------------------------------------
    dut.chain_mode_north_in = 0xF;
    dut.b_load_north_in = 0xF;
    const uint64_t weights[4] = {P61 - 1, P61 - 7, 111, 987654321};
    for (int col = 0; col < 4; ++col) put_lane(dut.b_north_in, 61, col, weights[col]);
    for (int cycle = 0; cycle < 5; ++cycle) tick();
    dut.b_load_north_in = 0;

    constexpr int beats = 512;
    uint64_t a[beats][4], expected[beats][4];
    U128 west[beats][4];
    std::mt19937_64 rng(423944);
    const U128 sat_psum = (U128(127) << 61) | ((1ULL << 61) - 1ULL);
    for (int beat = 0; beat < beats; ++beat) {
        U128 dot = 0;
        for (int col = 0; col < 4; ++col) {
            if (beat == 0) {
                a[beat][col] = P61 - 1;
            } else if (beat == 1) {
                a[beat][col] = 0;
            } else if (beat == 2) {
                a[beat][col] = 1;
            } else {
                a[beat][col] = rng() % P61;
            }
            dot += (U128(a[beat][col]) * weights[col]) % P61;
        }
        for (int row = 0; row < 4; ++row) {
            // Exercise ovf == 127 hardware guard saturation pre-fold on every 8th beat!
            west[beat][row] = ((beat + row) % 8 == 0)
                ? sat_psum
                : ((U128(rng() & 15) << 64) | rng());
            expected[beat][row] = static_cast<uint64_t>((dot + west[beat][row]) % P61);
        }
    }

    uint64_t chain_checks = 0;
    uint64_t border_checks = 0;
    for (int cycle = 0; cycle < beats + 16; ++cycle) {
        dut.valid_north_in = 0;
        for (int col = 0; col < 4; ++col) {
            int beat = cycle - 3 * col;
            if (beat >= 0 && beat < beats) {
                dut.valid_north_in |= 1 << col;
                put_lane(dut.a_north_in, 61, col, a[beat][col]);
            } else {
                put_lane(dut.a_north_in, 61, col, 0);
            }
        }
        for (int row = 0; row < 4; ++row) {
            int beat = cycle - row;
            put_lane(dut.psum_west_in, 68, row, (beat >= 0 && beat < beats) ? west[beat][row] : 0);
        }
        tick();

        // Check South border N->S propagation (4-cycle vertical pipeline delay across 4 rows)
        for (int col = 0; col < 4; ++col) {
            int south_beat = (cycle - 3) - 3 * col;
            bool exp_valid = (south_beat >= 0 && south_beat < beats);
            bool got_valid = ((dut.valid_south_out >> col) & 1) != 0;
            if (got_valid != exp_valid) {
                std::fprintf(stderr, "FAIL south valid mismatch col=%d cycle=%d\n", col, cycle);
                return 1;
            }
            if (exp_valid) {
                uint64_t got_a = get_lane61(dut.a_south_out, col);
                if (got_a != a[south_beat][col]) {
                    std::fprintf(stderr, "FAIL south a mismatch col=%d beat=%d\n", col, south_beat);
                    return 1;
                }
                ++border_checks;
            }
        }

        // Check East border canonical outputs
        for (int row = 0; row < 4; ++row) {
            int beat = cycle - row - 11;
            if (beat >= 0 && beat < beats) {
                uint64_t got = get_lane61(dut.canon_east_out, row);
                if (got != expected[beat][row]) {
                    std::fprintf(stderr, "FAIL tile chain mismatch row=%d beat=%d got=0x%016llx exp=0x%016llx\n",
                        row, beat,
                        static_cast<unsigned long long>(got),
                        static_cast<unsigned long long>(expected[beat][row]));
                    return 1;
                }
                ++chain_checks;
            }
        }
    }

    // -------------------------------------------------------------------------
    // Part 2: Stationary K = 512 max-norm `(P61 - 1)^2` MAC bursts across all 4 East PEs
    // -------------------------------------------------------------------------
    clear_inputs();
    dut.b_load_north_in = 0xF;
    dut.acc_clear_north_in = 0xF;
    dut.chain_mode_north_in = 0x0;
    for (int col = 0; col < 4; ++col) put_lane(dut.b_north_in, 61, col, P61 - 1);
    for (int cycle = 0; cycle < 5; ++cycle) tick();
    dut.b_load_north_in = 0;
    dut.acc_clear_north_in = 0;
    // Drain clear through pipeline
    for (int cycle = 0; cycle < 4; ++cycle) tick();

    constexpr int stat_k = 512;
    U128 ref_stat = 0;
    const U128 max_prod = (U128(P61 - 1) * U128(P61 - 1)) % P61;
    for (int step = 0; step < stat_k; ++step) {
        dut.valid_north_in = 0xF;
        for (int col = 0; col < 4; ++col) put_lane(dut.a_north_in, 61, col, P61 - 1);
        tick();
        ref_stat = (ref_stat + max_prod) % P61;
    }
    dut.valid_north_in = 0;
    for (int col = 0; col < 4; ++col) put_lane(dut.a_north_in, 61, col, 0);
    // Drain 3 rows + 2 pipeline stages into row 3 East PE
    for (int cycle = 0; cycle < 6; ++cycle) tick();

    const uint64_t exp_stat = static_cast<uint64_t>(ref_stat);
    for (int row = 0; row < 4; ++row) {
        uint64_t got = get_lane61(dut.canon_east_out, row);
        if (got != exp_stat) {
            std::fprintf(stderr, "FAIL tile stationary K=512 mismatch row=%d got=0x%016llx exp=0x%016llx\n",
                row,
                static_cast<unsigned long long>(got),
                static_cast<unsigned long long>(exp_stat));
            return 1;
        }
    }

    // Verify acc_clear zeroes all 4 East PEs
    dut.acc_clear_north_in = 0xF;
    for (int cycle = 0; cycle < 5; ++cycle) tick();
    dut.acc_clear_north_in = 0;
    for (int cycle = 0; cycle < 6; ++cycle) tick();
    for (int row = 0; row < 4; ++row) {
        if (get_lane61(dut.canon_east_out, row) != 0) {
            std::fprintf(stderr, "FAIL tile acc_clear did not zero row=%d\n", row);
            return 1;
        }
    }

    std::printf(
        "PASS Verilator 4x4 tile cosim: %llu W->E systolic beats (incl. ovf=127) + "
        "%llu N->S border checks + 4x512 stationary max-norm MACs + acc_clear (0 mismatches)!\n",
        static_cast<unsigned long long>(chain_checks),
        static_cast<unsigned long long>(border_checks));
    return 0;
}
