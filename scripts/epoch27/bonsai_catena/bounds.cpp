// Generated scalar host functions come from Catena. The loop, scale import,
// ordering of FP operations, and branch-and-bound selection are C++ controls.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <stdexcept>
#include <vector>
#ifdef NDEBUG
#error checks must stay enabled
#endif
#define __host__
#define catena_assert(x) assert(x)
#include "generated.inc"
#undef catena_assert
#undef __host__

constexpr int N = 248320, K = 5120, R = 72, B = 512 * 127;
constexpr int BYTES = K / 128 * 28;
static_assert(uint64_t(2) * B * 17408 < (uint64_t(1) << 32));

using Scores = std::array<float, R>;
using Dots = std::array<uint64_t, R>;
struct Row {
    uint32_t id;
    float scale;
    int16_t x[K];
    float logits[N];
};
static_assert(sizeof(Row) == 8 + 2 * K + 4 * N);
static Row rows[R];
static uint16_t input[K][R];

template <class F> inline void trits(const uint8_t *p, F f) {
    int idx = 0;
    for (int group = 0; group < K / 128; group++, p += 28) {
        int base = 0;
        for (int width : {16, 8, 2}) {
            for (int power = 1; power <= (width == 2 ? 27 : 81); power *= 3) {
                for (int i = 0; i < width; i++)
                    f(idx++, p[base + i], power, group);
            }
            base += width;
        }
    }
}

struct Column {
    unsigned char scale[K / 128];
    float step;
    explicit Column(const uint8_t *p) {
        float d[K / 128], peak = 0;
        for (int g = 0; g < K / 128; g++) {
            _Float16 a;
            memcpy(&a, p + g * 28 + 26, 2);
            d[g] = float(a);
            assert(d[g] >= 0 && std::isfinite(d[g]));
            peak = std::max(peak, d[g]);
        }
        step = peak / 127.f;
        for (int g = 0; g < K / 128; g++)
            scale[g] = peak == 0 ? 0 : std::round(double(d[g]) * 127. / peak);
    }
    float score(uint32_t u, int r) const {
        return float((int64_t(u) - B * K) * double(rows[r].scale) * double(step));
    }
};

bool better(float a, int i, float b, int j) { return a > b || (a == b && i < j); }

void check_term(int x, int byte, int power, int scale, int t) {
    uint64_t exact = 0, bound = 0;
    const unsigned high = (x + 512) / 4;
    catena_fn_exact(0, x + 512, byte, power, scale, &exact);
    catena_fn_interval(0, high, byte, power, scale, &bound);
    const int w = t * scale;
    const int coarse = 4 * (int(high) - 128) * w;
    assert(exact == uint64_t(B + x * w));
    assert(uint32_t(bound) == uint32_t(B + coarse + 3 * std::min(w, 0)));
    assert((bound >> 32) == uint32_t(B + coarse + 3 * std::max(w, 0)));
    assert(uint32_t(bound) <= exact && exact <= (bound >> 32));
}

void smoke() {
    // Cover the entire legal domain of a decoded ternary digit and
    // every packed byte/plane with an independent recurrence.
    for (int x = -511; x <= 511; x++)
        for (int s = 0; s <= 127; s++)
            for (int t = -1; t <= 1; t++)
                check_term(x, ((t + 1) * 256 + 2) / 3, 1, s, t);
    for (int b = 0; b < 256; ++b) {
        int v = b;
        for (int p = 1; p <= 81; p *= 3) {
            v *= 3;
            check_term(511, b, p, 127, (v >> 8) - 1);
            check_term(-511, b, p, 127, (v >> 8) - 1);
            v &= 255;
        }
    }
    // Five and four planes use denominators 243 and 81 respectively.
    for (int planes : {4, 5}) {
        int denom = planes == 4 ? 81 : 243;
        for (int word = 0; word < denom; word++) {
            int byte = (word * 256 + denom - 1) / denom;
            for (int i = 0, p = 1; i < planes; ++i, p *= 3)
                check_term(113, byte, p, 73, (word / (denom / (3 * p))) % 3 - 1);
        }
    }
    // Run a synthetic column at every scheduled K, with nonuniform
    // synthetic group scales. The final case saturates the upper 32-bit lane.
    int cols = 0;
    for (int i = 0; i < 257; ++i) {
        int k = i == 256 ? 5120 : std::array<int, 4>{5120, 6144, 5120, 17408}[i % 4];
        uint64_t a = 0, d = 0;
        int64_t exact = 0, lo = 0, hi = 0;
        for (int j = 0; j < k; ++j) {
            int x = (i * 129 + j * 101) % 1023 - 511, g = (j / 128 + i * 63) % 128;
            int t = (i + j) % 3 - 1;
            if (i == 255) {
                x = -511;
                g = 127;
                t = -1;
            }
            const int b = ((t + 1) * 256 + 2) / 3;
            catena_fn_exact(a, x + 512, b, 1, g, &a);
            catena_fn_interval(d, (x + 512) / 4, b, 1, g, &d);
            int w = t * g, center = 4 * ((x + 512) / 4 - 128) * w;
            exact += B + x * w;
            lo += B + center + 3 * std::min(w, 0);
            hi += B + center + 3 * std::max(w, 0);
        }
        assert(uint64_t(exact) == a && uint64_t(lo) == uint32_t(d) && uint64_t(hi) == (d >> 32));
        if (i == 255)
            assert(hi == 2LL * B * k);
        ++cols;
    }
    // Exhaust the two-output edge game from decision_contract.py using
    // actual generated arithmetic, including ties and negative activations.
    int cases = 0, singletons = 0, tie_errors = 0;
    for (int a = -4; a <= 4; a++)
        for (int b = -4; b <= 4; b++)
            for (int f = 0; f < 625; f++) {
                int weights = f;
                int64_t y[2], lo[2], hi[2];
                for (int j = 0; j < 2; j++) {
                    uint64_t exact = 0, interval = 0;
                    for (int x : {a, b}) {
                        int w = weights % 5 - 2;
                        weights /= 5;
                        int byte = w > 0 ? 171 : w == 0 ? 86 : 0;
                        catena_fn_exact(exact, x + 512, byte, 1, std::abs(w), &exact);
                        catena_fn_interval(interval, (x + 512) / 4, byte, 1, std::abs(w),
                                           &interval);
                    }
                    y[j] = int64_t(exact) - 2 * B;
                    lo[j] = int64_t(uint32_t(interval)) - 2 * B;
                    hi[j] = int64_t(interval >> 32) - 2 * B;
                }
                int c = better(lo[1], 1, lo[0], 0), j = 1 - c;
                bool need = better(hi[j], j, lo[c], c);
                int chosen = need && better(y[j], j, y[c], c) ? j : c;
                int oracle = y[1] > y[0];
                assert(chosen == oracle);
                ++cases;
                singletons += !need;
                tie_errors += oracle != c && hi[j] == lo[c];
            }
    assert(cases == 50625 && tie_errors > 0);
    printf("signed_terms=%d packed_planes=%d scheduled_columns=%d decisions=%d "
           "singletons=%d errors_if_skipping_ties=%d PASS\n",
           1023 * 128 * 3, 256 * 5, cols, cases, singletons, tie_errors);
}

int main(int argc, char **argv) {
    smoke();
    if (argc == 1)
        return 0;
    if (argc != 3)
        throw std::runtime_error("usage: bounds MODEL CAPTURE");
    std::ifstream model(argv[1], std::ios::binary), capture(argv[2], std::ios::binary);
    if (!model.seekg(11121920))
        throw std::runtime_error("pinned GGUF header");
    std::vector<uint8_t> head(size_t(BYTES) * N);
    if (!model.read(reinterpret_cast<char *>(head.data()), head.size()) ||
        !capture.read(reinterpret_cast<char *>(rows), sizeof(rows)) || capture.peek() != EOF)
        throw std::runtime_error("short GGUF or unexpected capture size");
    for (int r = 0; r < R; ++r) {
        assert(rows[r].scale >= 0 && std::isfinite(rows[r].scale));
        for (int k = 0; k < K; ++k) {
            assert(rows[r].x[k] >= -511 && rows[r].x[k] <= 511);
            input[k][r] = rows[r].x[k] + 512;
        }
    }
    std::vector<Scores> upper(N);
    Scores threshold;
    threshold.fill(-INFINITY);
    std::array<int, R> leader{};
    for (int j = 0; j < N; j++) {
        const auto *p = head.data() + size_t(j) * BYTES;
        Column col(p);
        Dots exact{}, bounds{};
        trits(p, [&](int k, uint64_t byte, uint64_t power, int group) {
            for (int r = 0; r < R; ++r) {
                catena_fn_exact(exact[r], input[k][r], byte, power, col.scale[group], &exact[r]);
                catena_fn_interval(bounds[r], input[k][r] / 4, byte, power, col.scale[group],
                                   &bounds[r]);
            }
        });
        for (int r = 0; r < R; ++r) {
            assert(uint32_t(bounds[r]) <= exact[r] && exact[r] <= (bounds[r] >> 32));
            float expected = col.score(exact[r], r);
            assert(!memcmp(&expected, &rows[r].logits[j], 4));
            float lower = col.score(uint32_t(bounds[r]), r);
            upper[j][r] = col.score(bounds[r] >> 32, r);
            assert(lower <= expected && expected <= upper[j][r]);
            if (better(lower, j, threshold[r], leader[r])) {
                threshold[r] = lower;
                leader[r] = j;
            }
        }
        if ((j + 1) % 16384 == 0)
            fprintf(stderr, "checked %d columns\n", j + 1);
    }
    int total = 0, peak = 0, certified = 0;
    for (int r = 0; r < R; ++r) {
        int count = 0;
        // Use only packed bounds to choose rows. The fixture logits above
        // are an independent oracle and never enter this selection.
        std::vector<int> survivors;
        for (int j = 0; j < N; ++j) {
            if (j != leader[r] && !better(upper[j][r], j, threshold[r], leader[r]))
                continue;
            survivors.push_back(j);
        }
        count = int(survivors.size());
        assert(count > 0);
        float best = -INFINITY;
        int chosen = leader[r];
        if (count > 1)
            for (int j : survivors) {
                const auto *p = head.data() + size_t(j) * BYTES;
                Column col(p);
                uint64_t dot = 0;
                trits(p, [&](int k, uint64_t byte, uint64_t power, int g) {
                    catena_fn_exact(dot, input[k][r], byte, power, col.scale[g], &dot);
                });
                float score = col.score(dot, r);
                if (better(score, j, best, chosen)) {
                    best = score;
                    chosen = j;
                }
            }
        assert(chosen == int(rows[r].id));
        total += count;
        peak = std::max(peak, count);
        certified += count == 1;
    }
    printf("logit_bits_match=%d bounds_match=%d greedy_match=%d survivors=%d max_per_draw=%d "
           "singleton=%d refinement_dots=%d\n",
           R * N, R * N, R, total, peak, certified, total - certified);
}
