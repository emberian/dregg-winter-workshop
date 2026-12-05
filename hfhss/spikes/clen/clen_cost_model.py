"""Cost of the CLEN looped core (notes/clen-looped-core.md, section 2) on the measured C127 GPU datapath.

The measured primitives come from notes/gpu-fhe-rx6750xt.md (RX 6750 XT, n = 512, N = 9216, idle host, one
submission, AMDVLK). Each is for one plaintext prime; exact CRT runs both primes, so every device and bus cost
below is doubled. Everything else is an assumption, listed in ASSUMED. Nothing here measures CLEN.

The datapath encodes a T x K activation (T <= n = 512 tokens) as K R-ciphertexts, one per channel, with the
tokens on the X-coefficient axis. Its ct x ct product is a contraction over channels, sum_k f_k(X) g_k(Z).

  * A shift along tokens is multiplication by the monomial X^s: a public pointwise multiply in the NTT domain,
    with no key switch and no noise growth (|X^s| = 1). There is no wrap if T + s <= n.
  * A public linear map over channels, (W z)_m = sum_k W_km z_k(X), is a plaintext combination of channel
    ciphertexts.
  * An elementwise (token, channel) product of two activations is not a contraction. It needs CoeffToSlot /
    SlotToCoeff, O(sqrt n) key switches per R-ciphertext (notes/tpu-mxu-matrix-fhe-datapath.md, "Other matrix
    encodings"). None of it is implemented. The current plaintext primes (2,096,009 and 2,091,437) are 1 mod 127
    but not 1 mod 2n = 1024, so they give no token slots: new primes would be needed too.
  * The scheme is exact BGV over t_0 t_1 ~ 2^40.98 with no plaintext rescale. A value that would outgrow it, or
    a third ct x ct product since the last encryption, needs a client refresh: download, decrypt, rescale to
    INT8, re-encrypt, upload. The bit tracker below places the refreshes.
"""
import argparse, json, math

N_RING = 512
PLAINTEXT_PRIMES = 2
MEASURED = {
    "relin_r2_ms": 28.3,             # relinearize one R2 ciphertext, keys resident, one submission
    "tensor_gemm_ms_k5120": 38.8,    # full ct x ct tensor GEMM (int8 kernel, minimum), K = 5120, 512 x 512 out
    "r2_key_inner_product_ms": 2.67,  # one R2 key inner product, a-halves resident
    "download_r2_ms": 57.7,          # one relinearized R2 ciphertext (2 components x 2 RNS limbs)
    "upload_4comp_ms": 36.6,         # a 4-component tensor ciphertext
}
ASSUMED = {
    "r_keyswitch_ms": MEASURED["relin_r2_ms"] / N_RING,  # an R2 relin is n R-ciphertexts; size-linear.
    # A relin switches two secrets with one shared ModDown, so this may be high by up to ~2x; an R switch
    # also pays fixed ModUp/ModDown work, so it may be low. Read every conversion figure as +-2x.
    "conversion_ms": math.isqrt(N_RING) * (MEASURED["relin_r2_ms"] + MEASURED["r2_key_inner_product_ms"]) / N_RING,
    # hoisted BSGS: ~sqrt(n) giant steps pay a whole key switch, the baby steps a key inner product.
    "ctpt_fraction": 0.5,            # a ct x pt tensor: one right component instead of two, no relin. Not built.
    "upload_r2_ms": MEASURED["upload_4comp_ms"] / 2,
    "plaintext_bits": math.log2(2_096_009 * 2_091_437 / 2),  # exact while |value| < t_0 t_1 / 2
    "ctct_per_encryption": 2,        # the measured noise budget carries two ct x ct products
    "weight_bits": 7,                # |INT8| <= 127
    "activation_bits": 7,            # a fresh or refreshed activation is INT8 too
    "scalar_bits": 8,                # a public fixed-point gate (a, b in clen_train.py)
    "conv_taps": 16,
    "client_ms_per_refresh": None,   # client decrypt / encrypt: not counted
}


def matmul_ms(K, M, secret):
    tiles = math.ceil(M / N_RING)
    gemm = MEASURED["tensor_gemm_ms_k5120"] * K / 5120
    one = tiles * (gemm + MEASURED["relin_r2_ms"]) if secret else tiles * gemm * ASSUMED["ctpt_fraction"]
    return PLAINTEXT_PRIMES * one


def conversions_ms(count):
    return PLAINTEXT_PRIMES * count * ASSUMED["conversion_ms"]


def slot_products_ms(count):
    return PLAINTEXT_PRIMES * count * ASSUMED["r_keyswitch_ms"]


def conv_ms(width):
    """public delay-line taps: per tap and channel one pass over an R-ciphertext (2 components x 2 RNS limbs,
    read and written) at the card's 432 GB/s; channels share ciphertexts 18 to one, so this is generous."""
    r_ct_bytes = 2 * 2 * DEG_W_N * 8
    return PLAINTEXT_PRIMES * width * ASSUMED["conv_taps"] * 2 * r_ct_bytes / 432e9 * 1e3


DEG_W_N = 18 * N_RING


def refresh_ms(width):
    """download and re-upload a 512 x width activation (width R-ciphertexts = width / 512 R2 ciphertexts)."""
    return PLAINTEXT_PRIMES * width / N_RING * (MEASURED["download_r2_ms"] + ASSUMED["upload_r2_ms"])


class Tracker:
    """Plaintext magnitude (bits) and ct x ct count of each live tensor; refreshes an input when an op's
    output would not fit. Refreshed values come back as INT8 (8 bits) under a fresh encryption."""

    def __init__(self, secret):
        self.secret, self.refreshes, self.refresh_ms, self.products = secret, 0, 0.0, 0

    def fresh(self, width):
        return {"bits": ASSUMED["activation_bits"], "ctct": 0, "width": width}

    def refresh(self, t):
        self.refreshes += 1
        self.refresh_ms += refresh_ms(t["width"])
        t.update(bits=ASSUMED["activation_bits"], ctct=0)

    def op(self, inputs, out_bits, ctct, width):
        """out_bits(list of input bits) -> bits; ctct: whether the op is a ct x ct product."""
        budget, cap = ASSUMED["plaintext_bits"], ASSUMED["ctct_per_encryption"]
        for _ in range(len(inputs) + 1):
            bits = out_bits([t["bits"] for t in inputs])
            depth = max(t["ctct"] for t in inputs) + (1 if ctct else 0)
            if bits <= budget and depth <= cap:
                if ctct:
                    self.products += 1
                return {"bits": bits, "ctct": depth, "width": width}
            # refresh against the limit that binds: magnitude first, else the ct x ct count
            fresh = ASSUMED["activation_bits"]
            if bits > budget:
                worst = max((t for t in inputs if t["bits"] > fresh), key=lambda t: t["bits"], default=None)
            else:
                worst = max((t for t in inputs if t["ctct"] > 0), key=lambda t: t["ctct"], default=None)
            if worst is None:
                raise SystemExit(f"an op does not fit even on fresh INT8 inputs ({bits:.1f} bits)")
            self.refresh(worst)
        raise SystemExit("refresh loop did not converge")


def block(tr, z, d, h, experts, mixer):
    """one PolyBlock of spikes/clen/clen_train.py; returns (new z, ms excluding refreshes, conversion ms)."""
    W, S, sec = ASSUMED["weight_bits"], ASSUMED["scalar_bits"], tr.secret
    lin = lambda K: (lambda b: b[0] + W + math.log2(K))
    ms = 0.0
    c = tr.op([z], lambda b: b[0] + W + math.log2(ASSUMED["conv_taps"]), False, d)   # delay lines
    ms += conv_ms(d)
    p = tr.op([c], lin(d), sec, d); ms += matmul_ms(d, d, sec)                         # P
    z = tr.op([z, p], lambda b: max(b[0], b[1] + S) + 1, False, d)                    # z + a P(...)
    if mixer == "router":
        hr = 3 * h // 2
        r = tr.op([z], lin(d), sec, experts); ms += matmul_ms(d, experts, sec)
        u = tr.op([z], lin(d), sec, hr); ms += matmul_ms(d, hr, sec)
        g = tr.op([r], lambda b: 2 * b[0], True, experts)                              # (z R)^2
        v = tr.op([g, u], lambda b: b[0] + b[1], True, hr)                              # g * (z U)
        m = tr.op([v], lin(hr), sec, d); ms += matmul_ms(hr, d, sec)
        conv = conversions_ms(experts + 2 * hr)                                        # zR, zU in; v out
        ms += conv + slot_products_ms(experts + hr)
    else:
        w1 = tr.op([z], lin(d), sec, h)
        w2 = tr.op([z], lin(d), sec, h); ms += 2 * matmul_ms(d, h, sec)
        v = tr.op([w1, w2], lambda b: b[0] + b[1], True, h)
        m = tr.op([v], lin(h), sec, d); ms += matmul_ms(h, d, sec)
        conv = conversions_ms(3 * h)                                                   # w1, w2 in; v out
        ms += conv + slot_products_ms(h)
    z = tr.op([z, m], lambda b: max(b[0], b[1] + S) + 1, False, d)                    # z + b M(z)
    return z, ms, conv


def core(d, h, experts, mixer, secret, applications=8):
    tr = Tracker(secret)
    z = tr.fresh(d)
    ms = conv = 0.0
    for _ in range(applications):
        z, b, c = block(tr, z, d, h, experts, mixer)
        ms += b
        conv += c
    return {"compute_ms": ms, "conversion_ms": conv, "refreshes": tr.refreshes, "refresh_ms": tr.refresh_ms,
            "ctct_products": tr.products, "total_ms": ms + tr.refresh_ms}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--out", help="write the rows as JSON here")
    args = ap.parse_args()
    out = {"measured": MEASURED, "assumed": ASSUMED, "plaintext_primes": PLAINTEXT_PRIMES, "rows": []}
    print(f"conversion {ASSUMED['conversion_ms']:.2f} ms per R-ciphertext per plaintext prime (+-2x); "
          f"plaintext budget {ASSUMED['plaintext_bits']:.2f} bits; both primes counted")
    print("per 512-token batch; 8 block applications (a 2-block core looped 4 times), h = 2d, 32 experts")
    for d in (1024, 2048):
        for secret in (False, True):
            for mixer in ("router", "dense"):
                r = core(d, 2 * d, 32, mixer, secret)
                r.update(d=d, h=2 * d, weights="secret" if secret else "public", mixer=mixer,
                         prefill_ms_per_token=r["total_ms"] / N_RING)
                out["rows"].append(r)
                print(f"d={d:5d} {r['weights']:6s} {mixer:6s}: compute {r['compute_ms'] / 1e3:6.1f} s "
                      f"(conversions {100 * r['conversion_ms'] / r['compute_ms']:4.1f}%), "
                      f"refreshes {r['refreshes']:3d} = {r['refresh_ms'] / 1e3:5.1f} s, total "
                      f"{r['total_ms'] / 1e3:6.1f} s = {r['prefill_ms_per_token']:4.0f} ms/token over a 512-token prefill")
    print("decoding one token at a time does not amortise the 512-token ring: a decoded token costs the whole total.")
    if args.out:
        with open(args.out, "w") as f:
            json.dump(out, f, indent=1)


if __name__ == "__main__":
    main()
