"""FHE cost of the Koopman-bilinear, product-key-memory and tree-tensor architectures on our measured datapath.

Prices come from notes/gpu-fhe-rx6750xt.md (RX 6750 XT, AMDVLK, n = 512, N = 9,216, two 54-bit data primes):

  R2_RELIN_MS    28.3   one HybridR2 relinearization, one submission. An R2 ciphertext is n = 512 independent
                        RLWE ciphertexts over R (one per Z coefficient), so one R-sized key switch at full
                        occupancy costs R2_RELIN_MS / 512 = 55 us. Used for slot-wise products (relinearize a
                        degree-2 R ciphertext) and slot rotations (one key switch each). DERIVED, not measured as
                        an R-only kernel; the measured R-sized trace (7.4 ms for 32 R ciphertexts, 5 hoisted
                        automorphisms) gives 46 us per key switch, consistent.
  MODMAC_PER_S   2.78e11  54-bit modular MACs per second of the int8 dot-product GEMM kernel (1.08e10 in 38.8 ms).
  DOWN_GBPS      2.6    device-to-host. WAN figures are parameters, not measurements.

The magnitude budget. The scheme is exact BGV with plaintext modulus t0 t1 = 2^41.98, so an integer result is
exact while |m| < 2^40.98 (notes/c127-ctct-private-lora.md). There is no rescaling: every int8 GEMM over K
inputs adds 8 + log2 K bits, every product adds the bits of both operands. When the next operation would
exceed the budget the client must refresh (decrypt, truncate, re-encrypt): one round trip. This, not the
multiplicative depth, sets the number of round trips for every architecture below.

usage: cost_model.py [out.json]
"""
import json, math, sys

R2_RELIN_MS = 28.3
N_RING = 512
N_SLOTS = 9216
KS_US = R2_RELIN_MS * 1e3 / N_RING                 # one R-sized key switch, derived
MODMAC_PER_S = 1.08e10 / 38.8e-3
LIMBS_X_COMPS = 2 * 2                                  # ct x pt: 2 data primes x 2 ciphertext components
CTPT_MAC_PER_S = MODMAC_PER_S / LIMBS_X_COMPS          # logical ct x pt MACs per second, slots full
BUDGET_BITS = 40.98
ACT_BITS = 8                                           # activations re-quantised to int8 at each refresh
W_BITS = 8
REFRESH_BYTES_PER_ELEM = (2 * 38 + 2 * 54) / 8         # download (q_out wire, 2 comps) + seeded upload (2 primes)


def gemm_bits(k, w_bits=W_BITS):
    return w_bits + math.log2(k)


class Ops:
    """Per decoded token, amortised over N_SLOTS / d tokens (slots full). Counts:
    macs: ct x pt multiply-accumulates; prods: slot-wise ct x ct products (each one relinearisation);
    rots: slot rotations, in elements; depth: sequential ct x ct products; refreshes: client round trips forced
    by the magnitude budget; refresh_elems: elements sent through those round trips."""

    def __init__(self):
        self.macs = self.prods = self.rots = 0.0
        self.depth = 0
        self.refreshes = 0
        self.refresh_elems = 0.0
        self.bits = ACT_BITS
        self.log = []
        self.scaled_pt = 0                                 # plaintext multiplications by fixed-point values

    def _need(self, new_bits, width, what):
        if new_bits > BUDGET_BITS:
            self.refreshes += 1
            self.refresh_elems += width
            self.log.append(f"refresh before {what} ({new_bits:.1f} bits > {BUDGET_BITS})")
            self.bits = ACT_BITS
            return True
        return False

    def gemm(self, k, n, what, w_bits=W_BITS):
        if self._need(self.bits + gemm_bits(k, w_bits), k, what):
            pass
        self.bits += gemm_bits(k, w_bits)
        self.macs += k * n
        self.scaled_pt += 1

    def product(self, n, other_bits, what, width_in):
        """Slot-wise product of the current value (self.bits) with a value of other_bits, n elements."""
        nb = self.bits + other_bits
        if nb > BUDGET_BITS:
            self.refreshes += 1
            self.refresh_elems += width_in
            self.log.append(f"refresh before {what} ({nb:.1f} bits > {BUDGET_BITS})")
            self.bits, other_bits = ACT_BITS, ACT_BITS
            nb = 2 * ACT_BITS
        self.bits = nb
        self.prods += n
        self.depth += 1

    def seconds(self):
        return {"ctpt_s": self.macs / CTPT_MAC_PER_S,
                "prod_s": self.prods * KS_US * 1e-6 / N_SLOTS,
                "rot_s": self.rots * KS_US * 1e-6 / N_SLOTS}


def koopman(d, L, F, Dk, gate_every_layer, mlp_every, lti_taps_bits):
    """Decode-time recurrence: u = x W_lift (d -> Dk), Z_t = Lambda Z_{t-1} + u_t (public Lambda), m = Z W_proj.
    The recurrence multiplies the state by Lambda once per token: in exact arithmetic that adds the bits of
    Lambda's fixed-point entries per token, so the state needs its own refresh every
    floor((budget - state bits) / lambda bits) tokens; counted separately in state_refresh_every_tokens."""
    o = Ops()
    for l in range(L):
        o.gemm(d, Dk, f"W_lift[{l}]")
        u_bits = o.bits
        o.bits = u_bits + lti_taps_bits                           # one application of the public kernel
        o.scaled_pt += 1
        if gate_every_layer:
            o.product(Dk, gemm_bits(d) + ACT_BITS, f"gate[{l}]", Dk)
        o.gemm(Dk, d, f"W_proj[{l}]")
        if (l % mlp_every) == mlp_every - 1:
            o.gemm(d, 2 * F, f"W1,W2[{l}]")
            o.product(F, o.bits, f"bilinear[{l}]", 2 * F)
            o.gemm(F, d, f"W3[{l}]")
    state_bits = ACT_BITS + gemm_bits(d)
    every = max(0, int((BUDGET_BITS - state_bits) // lti_taps_bits))
    return o, {"state_refresh_every_tokens": every, "state_elems": Dk * L}


def ttn(d, levels, R, F):
    o = Ops()
    for l in range(levels):
        o.gemm(d, 2 * R, f"W_a,W_b[{l}]")
        o.product(R, o.bits, f"tree[{l}]", 2 * R)                 # h(t) with the cached h(t - 2^l)
        o.gemm(R, d, f"W_o[{l}]")
    o.gemm(d, 2 * F, "readout W1,W2")
    o.product(F, o.bits, "readout", 2 * F)
    o.gemm(F, d, "readout W3")
    return o, {}


def pkm(d, n_sub, dk, P):
    """One memory read, factored order: s = q K (ct x pt), a = s1^P, b = s2^P (log2 P squarings),
    T_i = sum_j b_j V_ij (ct x pt, n_sub^2 d MACs), out = sum_i a_i T_i (n_sub d products)."""
    o = Ops()
    o.gemm(d, 2 * dk, "W_q")
    o.gemm(dk, 2 * n_sub, "subkeys")
    for _ in range(int(math.log2(P))):
        o.product(2 * n_sub, o.bits, "square", 2 * n_sub)
    o.gemm(n_sub, n_sub * d, "T = b V")
    t_bits = o.bits
    o.product(n_sub * d, t_bits, "a . T", n_sub * d)
    o.rots += n_sub * d                                            # broadcast a_i across d slots
    return o, {"memory_params": n_sub * n_sub * d}


def dense_bilin(d, P):
    F = P // (3 * d)
    o = Ops()
    o.gemm(d, 2 * F, "W1,W2")
    o.product(F, o.bits, "bilinear", 2 * F)
    o.gemm(F, d, "W3")
    return o, {"F": F}


def report(name, o, extra, d, wan_mbps, rtt_ms=50):
    s = o.seconds()
    tot = sum(s.values())
    wan = o.refresh_elems * REFRESH_BYTES_PER_ELEM * 8 / (wan_mbps * 1e6) + o.refreshes * rtt_ms / 1e3
    r = {"name": name, "macs_per_token": o.macs, "slot_products_per_token": o.prods,
         "rotations_per_token": o.rots, "product_depth": o.depth, "refreshes_per_token": o.refreshes,
         "refresh_bytes_per_token": o.refresh_elems * REFRESH_BYTES_PER_ELEM,
         "device_s_per_token_batched": tot, **s,
         # CKKS-style approximate scheme: each product and each multiplication by a fixed-point plaintext
         # consumes a level; integer (e.g. ternary) weights with public scales folded downstream do not
         "ckks_levels_fixed_point_weights": o.depth + o.scaled_pt,
         "ckks_levels_integer_weights": o.depth,
         f"refresh_wire_s_per_token_at_{wan_mbps}_mbps_{rtt_ms}ms_rtt": wan, "first_refreshes": o.log[:4], **extra}
    print(f"{name:44s} MACs {o.macs:9.3g}  prods {o.prods:9.3g}  depth {o.depth:3d}  refreshes {o.refreshes:3d}  "
          f"device {tot*1e3:8.2f} ms/tok  refresh traffic {r['refresh_bytes_per_token']/1e6:7.2f} MB/tok "
          f"({wan:6.2f} s at {wan_mbps} Mbit/s, {rtt_ms} ms RTT)  CKKS levels {o.depth + o.scaled_pt}")
    return r


def main():
    print(f"prices: R key switch {KS_US:.1f} us (derived), ct x pt {CTPT_MAC_PER_S:.3g} MAC/s, budget {BUDGET_BITS} bits, "
          f"int8 GEMM over K adds 8 + log2 K bits (K = 2048: {gemm_bits(2048):.0f})")
    res, wan = [], 100
    # the source note's own sizes: d = 4608, 24 layers, D_koop = 16384
    d, L, F = 4608, 24, 4 * 4608
    o, e = koopman(d, L, F, 16384, False, 2, 8); res.append(report("KBN as proposed (d 4608, 24L, gate/2L)", o, e, d, wan))
    o, e = koopman(d, L, F, 16384, True, 1, 8); res.append(report("KBN gated every layer (d 4608, 24L)", o, e, d, wan))
    d, L, F = 2048, 24, 5632
    o, e = koopman(d, L, F, 2048, True, 1, 8); res.append(report("Koopman-H3 (d 2048, 24L)", o, e, d, wan))
    o, e = ttn(2048, 6, 4096, 5632); res.append(report("tree, 6 levels, rank 4096 (d 2048)", o, e, 2048, wan))
    o, e = pkm(2048, 1024, 256, 2); res.append(report("PKM soft read P=2, 2^20 slots x 2048", o, e, 2048, wan))
    o, e = dense_bilin(2048, 1024 * 1024 * 2048); res.append(report("dense bilinear, same params (2.1e9)", o, e, 2048, wan))
    o, e = pkm(4608, 1024, 256, 2); res.append(report("PKM soft read P=2, 2^20 x 4608 (source)", o, e, 4608, wan))
    out = {"prices": {"r_key_switch_us_derived": KS_US, "ctpt_mac_per_s": CTPT_MAC_PER_S,
                      "budget_bits": BUDGET_BITS, "act_bits": ACT_BITS, "w_bits": W_BITS,
                      "refresh_bytes_per_element": REFRESH_BYTES_PER_ELEM, "wan_mbps": wan},
           "rows": res}
    if len(sys.argv) > 1:
        json.dump(out, open(sys.argv[1], "w"), indent=1)


if __name__ == "__main__":
    main()
