"""Cost of the CLEN looped core (notes/clen-looped-core.md) on the measured C127 GPU datapath.

Every input below is either a measurement from notes/gpu-fhe-rx6750xt.md (RX 6750 XT, n = 512, N = 9216,
idle host, one submission, AMDVLK) or a stated assumption. Nothing here is a measurement of CLEN.

The datapath encodes a T x K activation matrix (T <= n = 512 tokens) as K R-ciphertexts, one per channel, with
the tokens on the X-coefficient axis. Its ct x ct product is a contraction over channels (sum_k f_k(X) g_k(Z)).
That decides what CLEN's pieces cost:

  * a shift along tokens is multiplication by the monomial X^s: a public pointwise multiply in the NTT
    domain, no key switch, no noise growth (|X^s| = 1). No wrap if T + s <= n.
  * an elementwise (token, channel) product of two activations is not a contraction. It needs the
    activations moved to slot (CRT) packing and back: CoeffToSlot / SlotToCoeff, O(sqrt(n)) key switches
    per R-ciphertext (notes/tpu-mxu-matrix-fhe-datapath.md, "Other matrix encodings"). Not implemented, and
    the current plaintext primes (2,096,009 and 2,091,437, = 1 mod 127 but not 1 mod 2n = 1024) give no
    token slots at all: slot packing also needs new plaintext primes.
  * the scheme is exact BGV with two ~2^21 CRT plaintext primes: it carries two ct x ct products for INT8
    operands at K = 5120 (notes/c127-ctct-private-lora.md). It has no plaintext rescale, so a deeper
    chain needs a client refresh (decrypt, rescale, re-encrypt) or a different scheme.
"""
import argparse, json, math

N_RING = 512                 # tokens per ciphertext, and output columns per R2 tensor
RELIN_R2_MS = 28.3           # relinearize one R2 ciphertext, keys resident, one submission
TENSOR_GEMM_MS_K5120 = 38.8  # full ct x ct tensor GEMM (int8 kernel, minimum), K = 5120, 512 x 512 output
DOWNLOAD_R2_MS = 57.7        # download a relinearized ciphertext (2 components x 2 primes)
UPLOAD_R2_MS = 36.6 / 2      # upload measured for 4 components; 2 components assumed half
R2_COMPONENT_BYTES = 37_748_736
GPU_BW = 432e9

# Assumptions (not measured):
R_KEYSWITCH_MS = RELIN_R2_MS / N_RING   # an R-sized key switch: R2 is n R-ciphertexts, cost linear in size
CTS_KEYSWITCHES = 2 * math.isqrt(N_RING)  # BSGS linear transform on the token axis, ~2 sqrt(n) key switches
# Hoisted BSGS shares one ModUp across the baby steps, so only the ~sqrt(n) giant steps pay a whole key
# switch; a baby step then costs one key inner product (2.67 ms per R2 key, resident a-halves -> / n).
CTS_HOISTED_MS = math.isqrt(N_RING) * (RELIN_R2_MS + 2.67) / N_RING
CTPT_FRACTION = 0.5          # ct x pt tensor: the right operand has one component instead of two, no relin
PRODUCTS_PER_SEGMENT = 2     # exact products the measured parameters carry before a refresh


def matmul_ms(K, M, secret_weights):
    """T(512) x K activations times a K x M weight matrix."""
    tiles = math.ceil(M / N_RING)
    gemm = TENSOR_GEMM_MS_K5120 * K / 5120
    if secret_weights:
        return tiles * (gemm + RELIN_R2_MS)
    return tiles * gemm * CTPT_FRACTION


HOISTED = True


def conversion_ms():
    """one CoeffToSlot or SlotToCoeff of one R-ciphertext (one channel, 512 tokens)."""
    return CTS_HOISTED_MS if HOISTED else CTS_KEYSWITCHES * R_KEYSWITCH_MS


def elementwise_ms(conversions, products):
    """`conversions` R-ciphertexts moved between packings, `products` slot products each followed by an
    R-sized relinearization."""
    return conversions * conversion_ms() + products * R_KEYSWITCH_MS


def mixer_elementwise(d, h, experts, mixer):
    """conversions and slot products of one channel mixer. A tensor is converted once and can stay in slots:
    router: zR and zU in, g = (zR)^2 and g * zU in slots, the product out; dense: zW1, zW2 in, product out."""
    if mixer == "router":
        hr = 3 * h // 2
        return experts + hr + hr, experts + hr
    return 2 * h + h, h


def conv_ms(width, taps):
    """public delay-line taps: per tap and channel one pointwise pass over an R ciphertext (read + write)."""
    r_ct_bytes = R2_COMPONENT_BYTES * 2 / N_RING
    return width * taps * 2 * r_ct_bytes / GPU_BW * 1e3


def refresh_ms(width):
    """client-aided refresh of T(512) x width: download, (client work not counted), upload."""
    return math.ceil(width / N_RING) * (DOWNLOAD_R2_MS + UPLOAD_R2_MS)


def clen_pass(d, h, experts, secret_weights, mixer):
    """one core block, as in spikes/clen/clen_train.py PolyBlock; returns (ms, sequential products)."""
    ms = conv_ms(d, 16) + matmul_ms(d, d, secret_weights)          # delay lines + P
    seq = 1 if secret_weights else 0
    ms += elementwise_ms(*mixer_elementwise(d, h, experts, mixer))
    if mixer == "router":
        hr = 3 * h // 2
        ms += matmul_ms(d, experts, secret_weights) + matmul_ms(d, hr, secret_weights)   # R, U
        ms += matmul_ms(hr, d, secret_weights)                        # V
        seq += (1 if secret_weights else 0) + 2 + (1 if secret_weights else 0)   # (zR)^2, then g * (zU)
    else:
        ms += 2 * matmul_ms(d, h, secret_weights) + matmul_ms(h, d, secret_weights)
        seq += (1 if secret_weights else 0) + 1 + (1 if secret_weights else 0)
    return ms, seq


def main():
    global HOISTED
    ap = argparse.ArgumentParser()
    ap.add_argument("--unhoisted", action="store_true", help="price conversions as 2 sqrt(n) whole key switches")
    ap.add_argument("--out", help="write the rows as JSON here")
    args = ap.parse_args()
    HOISTED = not args.unhoisted
    out = {"inputs": {k: v for k, v in globals().items() if k.isupper()}, "rows": []}
    print(f"R-sized key switch {R_KEYSWITCH_MS * 1e3:.0f} us (assumed RELIN_R2 / n); one conversion per R-ciphertext "
          f"{CTS_KEYSWITCHES * R_KEYSWITCH_MS:.2f} ms unhoisted, {CTS_HOISTED_MS:.2f} ms hoisted; using "
          f"{'hoisted' if HOISTED else 'unhoisted'}")
    print("per 512-token batch; core of 2 blocks looped 4 times (8 block applications)")
    for d in (1024, 2048):
        h = 2 * d
        for secret in (False, True):
            for mixer in ("router", "dense"):
                blk, seq = clen_pass(d, h, 32, secret, mixer)
                depth = 8 * seq
                refreshes = max(0, math.ceil(depth / PRODUCTS_PER_SEGMENT) - 1)
                elem = 8 * elementwise_ms(*mixer_elementwise(d, h, 32, mixer))
                total = 8 * blk + refreshes * refresh_ms(max(d, 3 * h // 2))
                row = {"d": d, "h": h, "weights": "secret" if secret else "public", "mixer": mixer,
                       "block_ms": blk, "sequential_products": depth, "client_refreshes": refreshes,
                       "elementwise_share": elem / (8 * blk), "total_s": total / 1e3,
                       "prefill_s_per_token": total / 1e3 / N_RING, "decode_s_per_token": total / 1e3}
                out["rows"].append(row)
                print(f"d={d:5d} {row['weights']:6s} {mixer:6s}: block {blk / 1e3:6.2f} s "
                      f"(elementwise conversions {100 * row['elementwise_share']:4.1f}%), depth {depth:3d}, "
                      f"refreshes {refreshes:3d}, 8 applications + refreshes {row['total_s']:6.1f} s = "
                      f"{1e3 * row['prefill_s_per_token']:4.0f} ms/token over a 512-token prefill")
    print("decoding one token at a time does not amortise the 512-token ring: a decoded token costs the whole"
          " batch column above.")
    out["hoisted_conversions"] = HOISTED
    if args.out:
        json.dump(out, open(args.out, "w"), indent=1)


if __name__ == "__main__":
    main()
