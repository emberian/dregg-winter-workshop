// SPDX-License-Identifier: Apache-2.0 OR MIT
// verilator --cc --exe --build --top-module p61_systolic_tile_4x4 -Irtl rtl/p61_systolic_tile_4x4.v rtl/tb_p61_tile.cpp
#include "Vp61_systolic_tile_4x4.h"
#include <cstdint>
#include <cstdio>
#include <random>

using U128 = __uint128_t;
constexpr uint64_t p = (1ULL << 61) - (1ULL << 54) + 1;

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
uint64_t canon(const Port& port, int lane) {
    uint64_t v = 0;
    for (int bit = 0; bit < 61; ++bit) {
        int offset = lane * 61 + bit;
        v |= uint64_t((port[offset / 32] >> (offset % 32)) & 1) << bit;
    }
    return v;
}

int main() {
    Vp61_systolic_tile_4x4 dut;
    auto tick = [&] { dut.clk = 0; dut.eval(); dut.clk = 1; dut.eval(); };
    dut.rst_n = 0;
    tick();
    dut.rst_n = 1;
    dut.acc_clear_north_in = dut.valid_north_in = 0;
    dut.chain_mode_north_in = dut.b_load_north_in = 15;
    const uint64_t weights[] = {p - 1, p - 7, 111, 987654321};
    for (int col = 0; col < 4; ++col) put_lane(dut.b_north_in, 61, col, weights[col]);
    for (int cycle = 0; cycle < 5; ++cycle) tick();
    dut.b_load_north_in = 0;

    constexpr int beats = 512;
    uint64_t a[beats][4], expected[beats][4];
    U128 west[beats][4];
    std::mt19937_64 rng(423944);
    for (int beat = 0; beat < beats; ++beat) {
        U128 dot = 0;
        for (int col = 0; col < 4; ++col) {
            a[beat][col] = rng() % p;
            dot += U128(a[beat][col]) * weights[col];
        }
        for (int row = 0; row < 4; ++row) {
            west[beat][row] = (U128(rng() & 15) << 64) | rng();
            expected[beat][row] = (dot + west[beat][row]) % p;
        }
    }
    for (int cycle = 0; cycle < beats + 14; ++cycle) {
        dut.valid_north_in = 0;
        for (int col = 0; col < 4; ++col) {
            int beat = cycle - 3 * col;
            if (beat >= 0 && beat < beats) {
                dut.valid_north_in |= 1 << col;
                put_lane(dut.a_north_in, 61, col, a[beat][col]);
            }
        }
        for (int row = 0; row < 4; ++row) {
            int beat = cycle - row;
            put_lane(dut.psum_west_in, 68, row, (beat >= 0 && beat < beats) ? west[beat][row] : 0);
        }
        tick();
        for (int row = 0; row < 4; ++row) {
            int beat = cycle - row - 11;
            if (beat >= 0 && beat < beats && canon(dut.canon_east_out, row) != expected[beat][row]) {
                std::fprintf(stderr, "tile mismatch at row %d, beat %d\n", row, beat);
                return 1;
            }
        }
    }
    std::puts("All 2048 tile outputs matched the field reference.");
}
