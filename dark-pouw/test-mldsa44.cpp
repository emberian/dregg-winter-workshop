// SPDX-License-Identifier: AGPL-3.0-or-later
// llama-dark-pouw-test-mldsa44 [qa/mldsa44-kat.txt]: the C++ ML-DSA-44 signer and verifier against the NIST ACVP
// and dsig-mldsa known answers shared with dreggference-wire/tests/mldsa44.rs, plus tamper rejection and timing.
#include "dark-pouw.h"
#include "dpw-mldsa44.h"
#include "dpw-receipt.h"

#include <chrono>
#include <cstdio>
#include <cstring>
#include <fstream>
#include <map>
#include <memory>
#include <sstream>
#include <string>
#include <vector>

using namespace dpw;

namespace {

int g_fail = 0;

#define CHECK(cond, ...)                                                    \
    do {                                                                    \
        if (!(cond)) {                                                      \
            std::fprintf(stderr, "FAIL %s:%d: ", __FILE__, __LINE__);       \
            std::fprintf(stderr, __VA_ARGS__);                              \
            std::fprintf(stderr, "\n");                                     \
            ++g_fail;                                                       \
        }                                                                   \
    } while (0)

std::vector<uint8_t> unhex(const std::string & s) {
    std::vector<uint8_t> out;
    for (size_t i = 0; i + 1 < s.size(); i += 2) out.push_back((uint8_t) std::stoul(s.substr(i, 2), nullptr, 16));
    return out;
}

std::string shake_hex(const uint8_t * p, size_t n) {
    uint8_t h[32];
    shake256(p, n, h, sizeof(h));
    return hex(h, sizeof(h));
}

double now_us() {
    return std::chrono::duration<double, std::micro>(std::chrono::steady_clock::now().time_since_epoch()).count();
}

void check_sign_line(const std::map<std::string, std::string> & kv, bool local, const std::string & line) {
    const auto xi  = unhex(kv.at("xi"));
    const auto msg = unhex(kv.at("msg"));
    const auto ctx = unhex(kv.at("ctx"));
    auto key = std::make_unique<mldsa44_key>();
    mldsa44_keygen(xi.data(), *key);
    if (local) CHECK(shake_hex(key->pk.data(), key->pk.size()) == kv.at("pk_shake256"), "pk: %s", line.c_str());
    mldsa44_sig sig{};
    CHECK(mldsa44_sign(*key, msg.data(), msg.size(), ctx.data(), ctx.size(), sig), "sign: %s", line.c_str());
    CHECK(shake_hex(sig.data(), sig.size()) == kv.at("sig_shake256"), "sig: %s", line.c_str());
    CHECK(mldsa44_verify(key->pk, msg.data(), msg.size(), ctx.data(), ctx.size(), sig), "verify: %s", line.c_str());
    for (size_t at : { 0, 31, 32, 1200, 2335, 2336, 2415, 2419 }) {
        mldsa44_sig bad = sig;
        bad[at] ^= 1;
        CHECK(!mldsa44_verify(key->pk, msg.data(), msg.size(), ctx.data(), ctx.size(), bad), "sig byte %zu", at);
    }
    mldsa44_pk bad_pk = key->pk;
    bad_pk[700] ^= 1;
    CHECK(!mldsa44_verify(bad_pk, msg.data(), msg.size(), ctx.data(), ctx.size(), sig), "pk tamper accepted");
    const uint8_t other_ctx = 0x5A;
    CHECK(!mldsa44_verify(key->pk, msg.data(), msg.size(), &other_ctx, 1, sig), "ctx swap accepted");
}

} // namespace

int main(int argc, char ** argv) {
    const std::string path = argc > 1 ? argv[1] : DPW_MLDSA44_KAT;
    std::ifstream in(path);
    if (!in) {
        std::fprintf(stderr, "cannot open %s\n", path.c_str());
        return 2;
    }
    int nist = 0, local = 0, derive = 0, worker = 0;
    std::string line;
    while (std::getline(in, line)) {
        if (line.empty() || line[0] == '#') continue;
        std::istringstream ss(line);
        std::string kind, tok;
        ss >> kind;
        std::map<std::string, std::string> kv;
        while (ss >> tok) {
            const size_t eq = tok.find('=');
            kv[tok.substr(0, eq)] = tok.substr(eq + 1);
        }
        if (kind == "nist-keygen") {
            auto key = std::make_unique<mldsa44_key>();
            mldsa44_keygen(unhex(kv.at("xi")).data(), *key);
            CHECK(shake_hex(key->pk.data(), key->pk.size()) == kv.at("pk_shake256"), "%s", line.c_str());
            ++nist;
        } else if (kind == "nist-sign" || kind == "sign") {
            check_sign_line(kv, kind == "sign", line);
            ++(kind == "sign" ? local : nist);
        } else if (kind == "derive") {
            const auto dom  = unhex(kv.at("domain"));
            const auto seed = unhex(kv.at("seed"));
            const auto xi   = mldsa44_derive_seed(dom.data(), dom.size(), seed.data(), seed.size());
            CHECK(hex(xi.data(), xi.size()) == kv.at("xi"), "derive xi");
            auto key = std::make_unique<mldsa44_key>();
            mldsa44_keygen(xi.data(), *key);
            CHECK(shake_hex(key->pk.data(), key->pk.size()) == kv.at("pk_shake256"), "derive pk");
            if (dom == std::vector<uint8_t>(WORKER_MLDSA44_SEED_DOMAIN,
                                            WORKER_MLDSA44_SEED_DOMAIN + sizeof(WORKER_MLDSA44_SEED_DOMAIN) - 1) &&
                seed.size() == 57) {
                ed448_seed es{};
                std::memcpy(es.data(), seed.data(), es.size());
                const worker_identity id = worker_identity::from_seed(es);
                CHECK(id.mldsa44 && id.mldsa44->pk == key->pk, "worker_identity ML-DSA-44 key derivation");
                CHECK(id.mldsa44_pk_hash == sha256_bytes(key->pk.data(), key->pk.size()), "worker pk hash");
                const char * ctx = STREAM_RECEIPT_MLDSA44_CTX;
                const mldsa44_sig s = id.sign_mldsa44("x", 1, ctx);
                CHECK(mldsa44_verify(id.mldsa44->pk, "x", 1, ctx, std::strlen(ctx), s), "worker sign_mldsa44");
                ++worker;
            }
            ++derive;
        } else {
            CHECK(false, "unknown KAT line %s", kind.c_str());
        }
    }
    CHECK(nist == 2 && local >= 4 && derive == 1 && worker == 1, "KAT counts nist=%d local=%d derive=%d worker=%d", nist, local,
          derive, worker);

    auto key = std::make_unique<mldsa44_key>();
    const uint8_t xi[32] = { 7 };
    double t0 = now_us();
    mldsa44_keygen(xi, *key);
    const double keygen_us = now_us() - t0;
    uint8_t msg[47] = { 1, 2, 3 };
    const char * ctx = "dreggference/stream-receipt";
    mldsa44_sig sig{};
    const int reps = 200;
    t0 = now_us();
    for (int i = 0; i < reps; ++i) {
        msg[46] = (uint8_t) i;
        mldsa44_sign(*key, msg, sizeof(msg), ctx, std::strlen(ctx), sig);
    }
    const double sign_us = (now_us() - t0) / reps;
    t0 = now_us();
    bool all = true;
    for (int i = 0; i < reps; ++i) all &= mldsa44_verify(key->pk, msg, sizeof(msg), ctx, std::strlen(ctx), sig);
    const double verify_us = (now_us() - t0) / reps;
    CHECK(all, "timing verify");

    std::printf("ML-DSA-44 KAT: %d NIST + %d dsig-mldsa + %d derive vectors, %s\n", nist, local, derive,
                g_fail ? "FAILED" : "all match");
    std::printf("keygen %.0f us, sign %.0f us, verify %.0f us (47 B message)\n", keygen_us, sign_us, verify_us);
    return g_fail ? 1 : 0;
}
