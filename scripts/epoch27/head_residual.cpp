// Decision-only PTQ1_0 control. Usage and arithmetic in docs/notes/head-residual.md.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <immintrin.h>
#include <optional>
#include <stdexcept>
#include <vector>
#ifdef NDEBUG
#error Keep assertions enabled
#endif
constexpr int N = 248320, K = 5120, R = 72, G = K / 128;
using Block = std::array<uint8_t, 28>;
using Column = std::array<Block, G>;
struct Row {
    uint32_t id;
    float scale;
    int16_t x[K];
    float logits[N];
};
static_assert(sizeof(Row) == 8 + 2 * K + 4 * N);
static Row rows[R];
// Two- and three-trit packed corrections, addressed by base-3 weight
// rank and the corresponding two-bit activation residues.
static uint8_t two[16][9], three[64][27];
static std::vector<Column> head(N);
static int index_in_block(int b, int d) {
    return b < 16 ? b + 16 * d : b < 24 ? 80 + b - 16 + 8 * d : 120 + b - 24 + 2 * d;
}
static int planes(int b) { return b < 24 ? 5 : 4; }
static float fp16(const Block &w) {
    _Float16 x;
    memcpy(&x, w.data() + 26, 2);
    assert(std::isfinite(float(x)) && x >= 0);
    return float(x);
}
static int scale(const Block &w, float peak) {
    return peak == 0 ? 0 : std::round(double(fp16(w)) * 127. / peak);
}
static bool better(float x, int i, float y, int j) { return x > y || (x == y && i < j); }
static uint8_t correct(int byte, int digits, int n) {
    // Strip away the first two trits using the PTQ radix-256 recurrence.
    const int t = 9 * byte;
    int a = two[digits & 15][t >> 8], rem = t & 255;
    int b = n == 5 ? three[digits >> 4][(27 * rem) >> 8] : two[digits >> 4][(9 * rem) >> 8];
    return a + b; // no cross-nibble carry because both totals are <= 5*3
}

static void tables() {
    for (int n : {2, 3}) {
        int m = n == 2 ? 9 : 27;
        for (int digits = 0; digits < (1 << (2 * n)); ++digits)
            for (int rank = 0; rank < m; ++rank) {
                int value = rank, up = 0, down = 0;
                for (int d = n - 1; d >= 0; --d) {
                    int r = (digits >> (2 * d)) & 3, t = value % 3 - 1;
                    value /= 3;
                    up += t * r + 3 * std::max(0, -t);
                    down += 3 * std::max(0, t) - t * r;
                }
                auto code = uint8_t(up + 16 * down);
                if (n == 2)
                    two[digits][rank] = code;
                else
                    three[digits][rank] = code;
            }
    }
    // Check every byte, including noncanonical encodings, against individual trits.
    int cases = 0;
    for (int n : {4, 5})
        for (int digits = 0; digits < (1 << (2 * n)); ++digits)
            for (int byte = 0; byte < 256; ++byte) {
                int v = byte, up = 0, down = 0;
                for (int d = 0; d < n; d++) {
                    int r = (digits >> (2 * d)) & 3;
                    v *= 3;
                    int t = (v >> 8) - 1;
                    v &= 255;
                    up += t * r + 3 * std::max(0, -t);
                    down += 3 * std::max(0, t) - t * r;
                }
                assert(up >= 0 && up <= 15 && down >= 0 && down <= 15);
                assert(correct(byte, digits, n) == up + 16 * down);
                ++cases;
            }
    assert(cases == 327680 && sizeof(two) + sizeof(three) == 1872);
}
// Transpose the 128 omitted base-four digits into 26 PTQ strip keys, once per ambiguous draw.
struct Keys {
    uint16_t key[G][26];
    explicit Keys(const Row &x) {
        for (int g = 0; g < G; ++g)
            for (int b = 0; b < 26; ++b) {
                int a = 0;
                for (int d = 0; d < planes(b); ++d)
                    a |= ((x.x[g * 128 + index_in_block(b, d)] + 512) & 3) << (2 * d);
                key[g][b] = a;
            }
    }
};
struct Candidate {
    int id, lo, hi;
    float step, peak;
    int consumed = 0;
    float score(int v, const Row &r) const { return float(v * double(r.scale) * double(step)); }
    float lower(const Row &r) const { return score(lo, r); }
    float upper(const Row &r) const { return score(hi, r); }
    void consume(const Keys &keys, int group, const Column &packed) {
        assert(group >= 0 && group < G && consumed < G);
        const auto &bytes = packed[group];
        const int g = scale(bytes, peak);
        int l = 0, h = 0;
        for (int b = 0; b < 26; ++b) {
            int code = correct(bytes[b], keys.key[group][b], planes(b));
            l += code & 15;
            h += code >> 4;
        }
        lo += g * l;
        hi -= g * h;
        ++consumed;
        assert(lo <= hi && consumed <= G);
    }
};
struct Reading {
    int groups = 0, unique_rows = 0, completed = 0;
};
// 0: lockstep. 1: alternate the widest of leader and challenger.
// 2: same choice, blocks sorted on the fly by pre-indexed per-group scales.
static Reading decide(const Row &r, std::vector<Candidate> candidates, int mode) {
    if (candidates.size() == 1) {
        assert(candidates[0].id == int(r.id));
        return {};
    }
    Keys keys(r);
    std::vector<std::array<int, G>> order(candidates.size());
    for (size_t i = 0; i < candidates.size(); ++i) {
        for (int g = 0; g < G; ++g)
            order[i][g] = g;
        if (mode == 2)
            std::stable_sort(order[i].begin(), order[i].end(), [&](int a, int b) {
                return fp16(head[candidates[i].id][a]) > fp16(head[candidates[i].id][b]);
            });
    }
    Reading out;
    auto refine = [&](int i) {
        auto &c = candidates[i];
        out.unique_rows += c.consumed == 0;
        c.consume(keys, order[i][c.consumed], head[c.id]);
        ++out.groups;
        out.completed += c.consumed == G;
        // Independent per-step assertion. The control flow never consults the oracle score.
        assert(c.lower(r) <= r.logits[c.id] && r.logits[c.id] <= c.upper(r));
    };
    for (;;) {
        int leader = 0;
        for (int i = 1; i < int(candidates.size()); ++i) {
            auto &c = candidates[i];
            auto &l = candidates[leader];
            if (better(c.lower(r), c.id, l.lower(r), l.id))
                leader = i;
        }
        const auto &a = candidates[leader];
        int threat = -1;
        for (int j = 0; j < int(candidates.size()); ++j) {
            auto &c = candidates[j];
            if (j == leader || !better(c.upper(r), c.id, a.lower(r), a.id))
                continue;
            if (threat < 0 ||
                better(c.upper(r), c.id, candidates[threat].upper(r), candidates[threat].id))
                threat = j;
        }
        if (threat < 0) {
            assert(a.id == int(r.id));
            return out;
        }
        if (mode == 0) {
            for (int j = 0; j < int(candidates.size()); ++j)
                refine(j);
        } else {
            const auto &b = candidates[threat];
            refine(a.upper(r) - a.lower(r) > b.upper(r) - b.lower(r) ? leader : threat);
        }
    }
}
// Retain at most k competitive PTQ columns per draw. An arriving
// challenger borrows the current dense-scan column until insert returns.
// Tighten only on overflow, then again at the end.
template <int Slots> struct Streaming {
    struct Item {
        Candidate c;
        const Column *col;
    };
    std::array<Item, Slots + 1> live;
    std::array<Column, Slots> cache;
    int size = 0, copies = 0;
    Reading reads;
    std::optional<Keys> keys;
    void prune(const Row &r) {
        for (int j = 1; j < size; ++j) {
            const auto &a = live[0].c;
            const auto &b = live[j].c;
            if (better(b.lower(r), b.id, a.lower(r), a.id))
                std::swap(live[0], live[j]);
        }
        const auto &l = live[0].c;
        for (int i = 1; i < size;) {
            const auto &b = live[i].c;
            if (!better(b.upper(r), b.id, l.lower(r), l.id))
                live[i] = live[--size];
            else
                ++i;
        }
    }
    void fit(const Row &r, int limit) {
        assert(size <= Slots + 1 && limit >= 1);
        while (size > limit) {
            if (!keys)
                keys.emplace(r);
            int j = 1;
            for (int i = 2; i <= Slots && i < size; ++i) {
                auto &a = live[j].c;
                auto &b = live[i].c;
                if (better(a.upper(r), a.id, b.upper(r), b.id))
                    j = i;
            }
            auto &a = live[0].c;
            auto &b = live[j].c;
            if (a.upper(r) - a.lower(r) > b.upper(r) - b.lower(r))
                j = 0;
            auto &c = live[j].c;
            reads.unique_rows += c.consumed == 0;
            c.consume(*keys, c.consumed, *live[j].col);
            ++reads.groups;
            reads.completed += c.consumed == G;
            assert(c.lower(r) <= r.logits[c.id] && r.logits[c.id] <= c.upper(r));
            prune(r);
        }
    }
    void insert(const Row &r, const Candidate &c, const Column &packed) {
        if (size && !better(c.upper(r), c.id, live[0].c.lower(r), live[0].c.id))
            return;
        assert(size >= 0 && size <= Slots);
        live[size++] = {c, &packed};
        prune(r);
        fit(r, Slots);
        for (int i = 0; i < size; ++i)
            if (live[i].col == &packed) {
                auto it = std::find_if(cache.begin(), cache.end(), [&](auto &col) {
                    for (int j = 0; j < size; ++j)
                        if (live[j].col == &col)
                            return false;
                    return true;
                });
                assert(it != cache.end());
                *it = packed;
                live[i].col = &*it;
                ++copies;
            }
    }
    void finish(const Row &r, int i) {
        fit(r, 1);
        assert(size == 1 && live[0].c.id == int(r.id));
        printf("stream%d,%d,-1,%d,%d,%d,%d\n", Slots, i, reads.groups, reads.unique_rows,
               reads.completed, copies);
    }
};
static Streaming<1> single[R];
static Streaming<2> paircache[R];
static Streaming<4> quad[R];
static Streaming<8> octet[R];

alignas(64) static uint8_t h[R][K], low[R][K], high[R][K];
static int dot(const int8_t *w, const uint8_t *x) {
    auto acc = _mm512_setzero_si512();
    for (int i = 0; i < K; i += 64)
        acc = _mm512_dpbusd_epi32(acc, _mm512_load_si512(x + i), _mm512_load_si512(w + i));
    return _mm512_reduce_add_epi32(acc);
}
static void collect(std::array<std::vector<Candidate>, R> &pool) {
    for (int i = 0; i < R; ++i) {
        assert(rows[i].scale >= 0 && std::isfinite(rows[i].scale));
        for (int j = 0; j < K; ++j) {
            int v = rows[i].x[j] + 512;
            assert(v >= 1 && v <= 1023);
            h[i][j] = v / 4;
            low[i][j] = v & 255;
            high[i][j] = v / 256;
        }
    }
    for (int j = 0; j < N; ++j) {
        float peak = 0;
        for (auto &b : head[j])
            peak = std::max(peak, fp16(b));
        alignas(64) int8_t w[K];
        int pos = 0, neg = 0;
        for (int g = 0; g < G; ++g) {
            const auto &bytes = head[j][g];
            int m = scale(bytes, peak);
            for (int b = 0; b < 26; ++b) {
                int x = bytes[b];
                for (int d = 0; d < planes(b); ++d) {
                    x *= 3;
                    int v = m * ((x >> 8) - 1);
                    x &= 255;
                    w[g * 128 + index_in_block(b, d)] = v;
                    pos += std::max(v, 0);
                    neg += std::max(-v, 0);
                }
            }
        }
        for (int i = 0; i < R; ++i) {
            const auto &r = rows[i];
            int center = 4 * (dot(w, h[i]) - 128 * (pos - neg));
            int y = dot(w, low[i]) + 256 * dot(w, high[i]) - 512 * (pos - neg);
            Candidate c{j, center - 3 * neg, center + 3 * pos, peak / 127.f, peak};
            float score = c.score(y, r);
            assert(c.lo <= y && y <= c.hi && !memcmp(&score, &r.logits[j], 4));
            single[i].insert(r, c, head[j]);
            paircache[i].insert(r, c, head[j]);
            quad[i].insert(r, c, head[j]);
            octet[i].insert(r, c, head[j]);
            auto &p = pool[i];
            if (!p.empty() && !better(c.upper(r), c.id, p.front().lower(r), p.front().id))
                continue;
            bool newlead = p.empty() || better(c.lower(r), j, p.front().lower(r), p.front().id);
            if (newlead) {
                p.erase(std::remove_if(p.begin(), p.end(),
                                       [&](const auto &old) {
                                           return !better(old.upper(r), old.id, c.lower(r), j);
                                       }),
                        p.end());
            }
            p.push_back(c);
            if (newlead)
                std::swap(p[0], p.back());
        }
    }
}
int main(int argc, char **argv) {
    tables();
    if (argc == 1) {
        puts("lookup_bytes=1872 cases=327680 PASS");
        return 0;
    }
    if (argc != 3)
        throw std::runtime_error("usage: head_residual MODEL CAPTURE");
    std::ifstream f(argv[1], std::ios::binary), cap(argv[2], std::ios::binary);
    if (!f.seekg(11121920) || !f.read(reinterpret_cast<char *>(head.data()), N * sizeof(Column)) ||
        !cap.read(reinterpret_cast<char *>(rows), sizeof(rows)) || cap.peek() != EOF)
        throw std::runtime_error("fixture");
    std::array<std::vector<Candidate>, R> pools;
    collect(pools);
    puts("mode,draw,survivors,groups,rows_touched,rows_completed,rows_copied");
    for (int i = 0; i < R; ++i) {
        single[i].finish(rows[i], i);
        paircache[i].finish(rows[i], i);
        quad[i].finish(rows[i], i);
        octet[i].finish(rows[i], i);
    }
    for (int mode : {0, 1, 2})
        for (int i = 0; i < R; ++i) {
            auto result = decide(rows[i], pools[i], mode);
            printf("%d,%d,%zu,%d,%d,%d,0\n", mode, i, pools[i].size(), result.groups,
                   result.unique_rows, result.completed);
        }
}
