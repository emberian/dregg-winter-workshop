"""FHE cost of the Koopman-bilinear, product-key-memory and tree-tensor architectures on our measured datapath.

Prices (notes/gpu-fhe-rx6750xt.md, RX 6750 XT, AMDVLK, n = 512, N = 9,216, two 54-bit data primes; all of them
are for ONE plaintext prime, see INSTANCES):

  KS_US        47    one R-sized key switch at full occupancy, DERIVED: the resident-a R2 relinearisation
                     (32.0 ms) without its Z-column NTT (8.0 ms), divided by the n = 512 R-ciphertexts an R2
                     ciphertext is. The measured R-sized trace gives 7.4 ms / (32 ciphertexts x 3 hoisted
                     passes) = 77 us per pass; KS_US_HI uses that.
  MODMAC_PER_S 2.78e11  54-bit modular MACs per second of the int8 dot-product GEMM kernel (1.08e10 in 38.8 ms;
                     the 1.08e10 already counts both RNS data primes).
  SWITCH_MS    32.6  relin_switch_out, the step that produces the 38-bit q_out wire format (not used for
                     intermediate refreshes, which download modulo Q).

The magnitude budget. Exact integers below t0 t1 / 2 = 2^40.98 need BOTH plaintext-prime instances (two full
FHE evaluations combined by CRT): every device cost and every byte is paid twice (INSTANCES = 2). With no
rescaling, an int8 GEMM over K inputs adds 8 + log2 K bits and a product adds both operands' bits; when the
next operation would exceed the budget the client refreshes (decrypt, truncate, re-encrypt): one round trip.

The LTI ("Koopman") mixer. C127CtCt::causal_conv runs it as one plaintext multiply per ciphertext, but its
plaintext's normal-basis lift multiplies the noise by about 2^12 (a kernel shared across W-slots) to 2^30 (a
per-channel kernel), and the deployed n = 512 parameters have about 9 bits of stage-2 margin
(deployed_parameters_leave_no_noise_room_for_a_convolution_before_the_pass). So here the client applies the
public filter in clear during a refresh: zero server cost, one forced refresh per mixer.

Slot-wise products. The bilinear gate (x W1) * (x W2) is elementwise per token; our coefficient encoding cannot
do it (its X axis convolves). It needs a SIMD parameter set with t = 1 mod 2 n 127 and token-major slots, which
we have not built: SIMD_SLOTS and the per-product price are a HYPOTHETICAL parameter set at our ring size, and
the conversion between encodings is not priced. Rows report the product counts, which do not depend on it.

usage: cost_model.py [out.json]
"""
import json, math, sys

INSTANCES = 2
KS_US, KS_US_HI = (32.0 - 8.0) * 1e3 / 512, 7.4e3 / (32 * 3)
MODMAC_PER_S = 1.08e10 / 38.8e-3
LIMBS_X_COMPS = 2 * 2                                  # ct x pt: 2 RNS data primes x 2 ciphertext components
CTPT_MAC_PER_S = MODMAC_PER_S / LIMBS_X_COMPS          # logical ct x pt MACs per second, one instance
SIMD_SLOTS = 9216                                      # hypothetical: N fully split slots
BUDGET_BITS = math.log2(2_096_009 * 2_091_437 / 2)
ACT_BITS, W_BITS = 8, 8
# intermediate refresh, per element per instance: download (b, a) mod Q = 2 x 2 x 54 bits, upload seeded b = 2 x 54
REFRESH_BYTES_PER_ELEM = (2 * 2 * 54 + 2 * 54) / 8


def gemm_bits(k, w_bits=W_BITS):
    return w_bits + math.log2(k)


class Ops:
    """Per decoded token, amortised with the slots full. macs: ct x pt MACs; prods: slot-wise products;
    depth: sequential products; refreshes: client round trips; refresh_elems: elements through them."""

    def __init__(self):
        self.macs = self.prods = 0.0
        self.depth = self.refreshes = self.scaled_pt = 0
        self.server_lti = 0                                # mixers a non-interactive scheme would run itself
        self.refresh_elems = 0.0
        self.bits = ACT_BITS
        self.log = []

    def refresh(self, width, why):
        self.refreshes += 1
        self.refresh_elems += width
        self.log.append(f"refresh ({why})")
        self.bits = ACT_BITS

    def gemm(self, k, n, what, w_bits=W_BITS):
        if self.bits + gemm_bits(k, w_bits) > BUDGET_BITS:
            self.refresh(k, f"before {what}")
        self.bits += gemm_bits(k, w_bits)
        if self.bits > BUDGET_BITS:
            raise ValueError(f"{what}: {self.bits:.1f} bits do not fit even after a refresh")
        self.macs += k * n
        self.scaled_pt += 1

    def product(self, n, other_bits, what, width_in):
        """Slot-wise product of the current value (self.bits) with a value of other_bits, n elements."""
        if self.bits + other_bits > BUDGET_BITS:
            self.refresh(width_in, f"before {what}")
            other_bits = ACT_BITS
        self.bits += other_bits
        if self.bits > BUDGET_BITS:
            raise ValueError(f"{what}: does not fit even after a refresh")
        self.prods += n
        self.depth += 1

    def seconds(self, ks_us):
        return {"ctpt_s": INSTANCES * self.macs / CTPT_MAC_PER_S,
                "prod_s_hypothetical_simd": INSTANCES * self.prods * ks_us * 1e-6 / SIMD_SLOTS}


def koopman(d, L, F, Dk, gate_every_layer, mlp_every):
    """Per layer: u = x W_lift (d -> Dk); the client applies the public LTI filter at a forced refresh;
    optionally a gate v * LTI(u) with v = x W_v (d -> Dk); m = . W_proj (Dk -> d); a bilinear MLP every
    mlp_every layers. Decode needs the mixer state too: the client keeps it in clear (it refreshes every token
    anyway), which this model counts as no extra traffic beyond the mixer refresh."""
    o = Ops()
    for l in range(L):
        o.gemm(d, Dk, f"W_lift[{l}]")
        o.refresh(Dk, f"client-side LTI filter [{l}]")
        o.server_lti += 1
        if gate_every_layer:
            o.gemm(d, Dk, f"W_v[{l}]")                       # charged: the gate's own projection
            o.product(Dk, ACT_BITS, f"gate[{l}]", Dk)
        o.gemm(Dk, d, f"W_proj[{l}]")
        if (l % mlp_every) == mlp_every - 1:
            o.gemm(d, 2 * F, f"W1,W2[{l}]")
            o.product(F, o.bits, f"bilinear[{l}]", 2 * F)
            o.gemm(F, d, f"W3[{l}]")
    return o, {}


def ttn(d, levels, R, F):
    o = Ops()
    for l in range(levels):
        o.gemm(d, 2 * R, f"W_a,W_b[{l}]")
        o.product(R, o.bits, f"tree[{l}]", 2 * R)       # h(t) with the cached h(t - 2^l)
        o.gemm(R, d, f"W_o[{l}]")
    o.gemm(d, 2 * F, "readout W1,W2")
    o.product(F, o.bits, "readout", 2 * F)
    o.gemm(F, d, "readout W3")
    return o, {}


def pkm(d, n_sub, dk, P):
    """One memory read, factored order: s = q K (ct x pt), a = s1^P, b = s2^P (log2 P squarings),
    T_i = sum_j b_j V_ij (ct x pt, n_sub^2 d MACs), out = sum_i a_i T_i (n_sub d products)."""
    if P < 2 or P & (P - 1):
        raise ValueError("P must be a power of two")
    o = Ops()
    o.gemm(d, 2 * dk, "W_q")
    o.gemm(2 * dk, 2 * n_sub, "subkeys")                 # both query heads, 2 dk elements in
    for _ in range(int(math.log2(P))):
        o.product(2 * n_sub, o.bits, "square", 2 * n_sub)
    a_bits = o.bits
    o.gemm(n_sub, n_sub * d, "T = b V")
    o.product(n_sub * d, a_bits, "a . T", n_sub * d)
    return o, {"memory_params": n_sub * n_sub * d}


def dense_bilin(d, P):
    F = P // (3 * d)
    o = Ops()
    o.gemm(d, 2 * F, "W1,W2")
    o.product(F, o.bits, "bilinear", 2 * F)
    o.gemm(F, d, "W3")
    return o, {"F": F}


def report(name, o, extra, wan_mbps=100, rtt_ms=50):
    s = o.seconds(KS_US)
    s_hi = o.seconds(KS_US_HI)
    tot = sum(s.values())
    rb = INSTANCES * o.refresh_elems * REFRESH_BYTES_PER_ELEM
    wan = rb * 8 / (wan_mbps * 1e6) + o.refreshes * rtt_ms / 1e3
    r = {"name": name, "macs_per_token": o.macs, "slot_products_per_token": o.prods, "product_depth": o.depth,
         "refreshes_per_token": o.refreshes, "refresh_bytes_per_token": rb,
         "device_s_per_token": tot, "device_s_per_token_ks_hi": sum(s_hi.values()), **s,
         f"refresh_wire_s_per_token_{wan_mbps}mbps_{rtt_ms}ms": wan,
         # CKKS-style approximate scheme: each product and each multiplication by a fixed-point plaintext
         # consumes a level; integer (e.g. ternary) weights with public scales folded downstream do not
         # (a non-interactive scheme runs the LTI filter itself: one more fixed-point plaintext level each)
         "ckks_levels_fixed_point_weights": o.depth + o.scaled_pt + o.server_lti,
         "ckks_levels_integer_weights": o.depth,
         "first_refreshes": o.log[:4], **extra}
    print(f"{name:46s} MACs {o.macs:8.3g} prods {o.prods:8.3g} depth {o.depth:3d} refreshes {o.refreshes:3d} "
          f"device {tot*1e3:7.1f} ms/tok  refresh {rb/1e6:6.1f} MB/tok {wan:6.2f} s  "
          f"CKKS levels {o.depth + o.scaled_pt + o.server_lti}/{o.depth}")
    return r


def main():
    print(f"prices (per instance x {INSTANCES}): R key switch {KS_US:.0f}-{KS_US_HI:.0f} us (derived), "
          f"ct x pt {CTPT_MAC_PER_S:.3g} MAC/s, budget {BUDGET_BITS:.2f} bits, "
          f"refresh {REFRESH_BYTES_PER_ELEM} B/element/instance")
    res = []
    d, L, F = 4608, 24, 4 * 4608
    res.append(report("KBN as proposed (d 4608, 24L, gate/2L)", *koopman(d, L, F, 16384, False, 2)))
    res.append(report("KBN gated every layer (d 4608, 24L)", *koopman(d, L, F, 16384, True, 1)))
    res.append(report("Koopman-H3 (d 2048, 24L)", *koopman(2048, 24, 5632, 2048, True, 1)))
    res.append(report("tree, 6 levels, rank 4096 (d 2048)", *ttn(2048, 6, 4096, 5632)))
    res.append(report("PKM soft read P=2, 2^20 slots x 2048", *pkm(2048, 1024, 256, 2)))
    res.append(report("dense bilinear, same params (2.1e9)", *dense_bilin(2048, 1024 * 1024 * 2048)))
    res.append(report("PKM soft read P=2, 2^20 x 4608 (source)", *pkm(4608, 1024, 256, 2)))
    out = {"prices": {"instances": INSTANCES, "r_key_switch_us": [KS_US, KS_US_HI], "ctpt_mac_per_s": CTPT_MAC_PER_S,
                      "simd_slots_hypothetical": SIMD_SLOTS, "budget_bits": BUDGET_BITS, "act_bits": ACT_BITS,
                      "w_bits": W_BITS, "refresh_bytes_per_element_per_instance": REFRESH_BYTES_PER_ELEM},
           "rows": res}
    if len(sys.argv) > 1:
        json.dump(out, open(sys.argv[1], "w"), indent=1)


if __name__ == "__main__":
    main()
