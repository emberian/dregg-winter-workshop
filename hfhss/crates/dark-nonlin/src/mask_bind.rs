//! Binding a gate's `DPF` key to the key dealer's authenticated mask: `W = omega^{-r_top}` (and, for vector
//! payloads, `W_m = r_low^m W`) computed inside the MPC from the mask the wire zero-checks bind.
//!
//! ## Parties and what each knows
//! - `P`, the MAC preprocessor ([`SpdzLayerContext`]): holds the MAC key `alpha`; deals uniform authenticated
//!   `[rho]` (revealing `rho` to one input owner only), authenticated blinds, square tuples `([a], [a^2])` and
//!   Beaver triples `([a], [b], [ab])` it samples itself. Never sees an input, a mask part or a key.
//! - `c`, the gate's key dealer (a custodian, possibly corrupt): chooses the mask parts `r_a, r_b, r_c`, sends
//!   `r_a` to `a` and `r_b` to `b`, and generates the `DPF` keys. Knows its MAC key share `alpha_c` only.
//! - `a`, `b`, the evaluators: hold `x_a, x_b`, receive `r_a, r_b` and one key each. MAC key shares `alpha_a`,
//!   `alpha_b`.
//!
//! ## Steps (each "input" is: owner broadcasts `v - rho` against a `P`-dealt `[rho]`; each "open" of `[y]`
//! records `[y] - y` as a zero check; every zero check goes into the layer's batched MAC check)
//! 1. Mask input: `c` inputs `[r_c], [r_a], [r_b]`. The wire zero-check of party `p`
//!    (`[x_p] + [r_p] + [s_p] - 2^R [carry_p] - (u_p + s_p)`, [`crate::spline3pc`]) uses exactly this `[r_p]`,
//!    with `[x_p]`, `[carry_p]` input by `p` and the blind `[s_p]` dealt by `P`.
//! 2. Bits: `c` inputs `b_0..b_{R-1}` and wrap bits `w_0, w_1`, claimed to satisfy
//!    `sum_i 2^i b_i + 2^R (w_0 + 2 w_1) = r_a + r_b + r_c`. For each of these and each `carry_p`:
//!    square check with a `P`-dealt `([a], [a^2])`: open `e = b - a`, then `[b^2] = [a^2] + 2 e [a] + e^2` and
//!    `[b^2] - [b]` is a zero check.
//! 3. Linear tie: `sum_i 2^i [b_i] + 2^R ([w_0] + 2 [w_1]) - ([r_a] + [r_b] + [r_c])` is a zero check.
//! 4. `[W] = prod_{t < k} (1 + [b_{F+t}] (omega^{-2^t} - 1))`: `k - 1` Beaver products with `P`'s triples.
//!    `[r_low] = sum_{i < F} 2^i [b_i]`; vector payloads `[W_m] = [r_low] [W_{m-1}]` (`d` more products).
//! 5. Binding: evaluator `p` inputs `A^{(m)}_p = sum_i omega^i v^{(m)}_{p,i}` from its own `EvalFull` output;
//!    `[A^{(m)}_a] + [A^{(m)}_b] - [W_m]` is a zero check (it opens to `0` when everyone is honest).
//! 6. Scalar gates only: the evaluators input their shares of the bucket's coefficients (their `DPF`-rotated table
//!    dot products) and the MPC evaluates the output polynomial at `hat_low - [r_low]`, with `[r_low]` from step 4's
//!    bits and `P`'s Beaver triples. The key dealer deals neither `r_low` shares nor triples. `[y]` is then
//!    re-shared to the evaluators through a MAC-checked opening of `y - rho` (`P` deals `[rho]`, `rho_a` to `a`,
//!    `rho_b` to `b`), so the key dealer's output share is `0`. The evaluators' output shares are plain field
//!    elements fixed by that checked opening and `P`'s pads; a corrupt evaluator can still change its own.
//!
//! No party supplies `W`. With the bits in `{0, 1}`, `w < 4` and the tie, `sum_i 2^i b_i = S mod 2^R` for the
//! field value `S` of `[r_a] + [r_b] + [r_c]`, so `W = omega^{-r_top}` with `r_top = (S mod 2^R) >> F`
//! (`bits_tie_top_eq` and `mask_bound_key` in `lean/Hfhss/MaskBinding.lean`).
//!
//! ## Assumptions and what is left
//! - The simulation trusts the MAC preprocessor. For each scalar gate the key dealer shares two independent
//!   secret multiples of its DPF evaluation vector between the evaluators. Each evaluator applies the same
//!   table rotation to its tag shares as to its coefficient shares. The MAC computation verifies both products
//!   before using the authenticated coefficients in Horner evaluation. The key dealer never needs the rotation.
//! - Each wire check takes its input share from the caller's immutable layer input. Mask generation and the
//!   masked broadcast cannot replace that share. Converted ring inputs carry the preceding conversion's per-owner MAC into this check.
//! - `P` also deals the one-hot check tuples (`(x, x^2)`, vector gates `(x, x^2, y, x y)`), so the one-hot
//!   residual is the exact one `scalar_one_hot_sound` and `one_hot_sketch_soundness` count.
//! - Scalar gates: step 6 replaced the earlier output, where `c` dealt the `r_low` shares and the 2PC Beaver triples
//!   unchecked (kept as [`FaultInjection::legacy_scalar_output`] for the controls
//!   `scalar_r_low_old_accepts_new_rejects` and `output_triple_old_accepts_new_rejects`). The vector gate has no
//!   triples and its payload is bound by step 5.
//! - "Accepted" means the layer function returned `Ok` and [`SpdzLayerContext::verify_layer_batch`] passed. The
//!   one-hot residual is checked in the layer only (both evaluators compute it); the openings of the Beaver
//!   products and the wire checks are checked only by the MAC batch.

use crate::field61::{fp61_add, fp61_mul, fp61_neg, fp61_pow, fp61_root_of_unity, fp61_sub, AuthShare3};
use crate::prg::DrawRange;
use crate::spdz::SpdzLayerContext;
use crate::spline3pc::FaultInjection;

/// Shape of one gate type: `K = 2^k_bits` buckets, `F` fraction bits, ring `R = k_bits + F`, payload length `d + 1`.
#[derive(Clone, Copy, Debug)]
pub struct BindSpec {
    pub k_bits: usize,
    pub frac_bits: usize,
    pub payload_len: usize,
}

impl BindSpec {
    pub fn ring_bits(&self) -> usize {
        self.k_bits + self.frac_bits
    }
}

/// Which checks of one gate failed (zero checks that opened to a non-zero value).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct BindFlags {
    pub square_failed: bool,
    pub tie_failed: bool,
    pub binding_failed: bool,
}

/// One gate's authenticated computation on `P`'s auth stream, sub-draws counted by `j`.
pub(crate) struct GateMpc<'a> {
    ctx: &'a SpdzLayerContext,
    auth: &'a DrawRange,
    k: u64,
    j: u32,
    pub(crate) zs: Vec<AuthShare3>,
    /// Fault: the key dealer adds this to its broadcast share of the next opening.
    lie: Option<u64>,
}

impl<'a> GateMpc<'a> {
    pub(crate) fn new(ctx: &'a SpdzLayerContext, auth: &'a DrawRange, k: u64) -> Self {
        Self { ctx, auth, k, j: 0, zs: Vec::new(), lie: None }
    }

    fn next(&mut self) -> u32 {
        self.j += 1;
        self.j - 1
    }

    /// The owner of `v` broadcasts `v - rho` against `P`'s `[rho]`.
    pub(crate) fn input(&mut self, v: u64) -> AuthShare3 {
        let j = self.next();
        let (rho_sh, rho) = self.ctx.dealer_auth_random_at(self.auth, b"dark-nonlin/bind/input", self.k, j);
        rho_sh.add_public(fp61_sub(v, rho), self.ctx.alpha_shares())
    }

    fn public(&self, x: AuthShare3, c: u64) -> AuthShare3 {
        x.add_public(c, self.ctx.alpha_shares())
    }

    /// Open `[y]` and record `[y] - y`.
    fn open(&mut self, y: AuthShare3) -> u64 {
        let v = fp61_add(fp61_add(y.val[0], y.val[1]), y.val[2]);
        let v = match self.lie.take() {
            Some(d) => fp61_add(v, d),
            None => v,
        };
        self.zs.push(self.public(y, fp61_neg(v)));
        v
    }

    /// Record `[z]` as a zero check; `true` iff it opens to `0`.
    pub(crate) fn zero_check(&mut self, z: AuthShare3) -> bool {
        let v = fp61_add(fp61_add(z.val[0], z.val[1]), z.val[2]);
        self.zs.push(z);
        v == 0
    }

    /// `[x y]` with a `P`-dealt Beaver triple.
    pub(crate) fn mul(&mut self, x: AuthShare3, y: AuthShare3) -> AuthShare3 {
        let j = self.next();
        let (a, av) = self.ctx.dealer_auth_random_at(self.auth, b"dark-nonlin/bind/triple-a", self.k, j);
        let (b, bv) = self.ctx.dealer_auth_random_at(self.auth, b"dark-nonlin/bind/triple-b", self.k, j);
        let c = self.ctx.dealer_auth_at(self.auth, b"dark-nonlin/bind/triple-c", self.k, j, fp61_mul(av, bv));
        let d = self.open(x.sub(a));
        let e = self.open(y.sub(b));
        let z = c.add(b.scale(d)).add(a.scale(e));
        self.public(z, fp61_mul(d, e))
    }

    /// `b^2 = b` with a `P`-dealt square tuple; `true` iff the zero check opens to `0`.
    pub(crate) fn square_check(&mut self, b: AuthShare3) -> bool {
        let j = self.next();
        let (a, av) = self.ctx.dealer_auth_random_at(self.auth, b"dark-nonlin/bind/square-a", self.k, j);
        let a2 = self.ctx.dealer_auth_at(self.auth, b"dark-nonlin/bind/square-a2", self.k, j, fp61_mul(av, av));
        let e = self.open(b.sub(a));
        let b2 = self.public(a2.add(a.scale(fp61_add(e, e))), fp61_mul(e, e));
        self.zero_check(b2.sub(b))
    }
}

/// The key dealer's mask-side state of one gate after steps 1-4, waiting for the evaluators' `A` inputs.
pub(crate) struct BindPrep {
    k: u64,
    j: u32,
    zs: Vec<AuthShare3>,
    w: Vec<AuthShare3>,
    /// `[r_low] = sum_{i < F} 2^i [b_i]` (legacy dealer-`W` mode: the dealer's input).
    r_low: AuthShare3,
    flags: BindFlags,
}

/// `omega_K^{-2^t} = (omega_K^{K-1})^{2^t}` for `t < k_bits`.
pub fn omega_inv_pow2(k_bits: usize) -> Vec<u64> {
    let nu = fp61_pow(fp61_root_of_unity(k_bits), (1u64 << k_bits) - 1);
    let mut out = Vec::with_capacity(k_bits);
    let mut x = nu;
    for _ in 0..k_bits {
        out.push(x);
        x = fp61_mul(x, x);
    }
    out
}

/// The field values `c` inputs as bits `b_0..b_{R-1}, w_0, w_1` of `S = r_a + r_b + r_c`, and the `r_low` it
/// builds a vector payload from. Honest unless a [`FaultInjection`] bit fault targets `gate`.
pub(crate) fn dealer_bits(spec: &BindSpec, gate: usize, s: u64, r_low: u64, faults: &FaultInjection) -> (Vec<u64>, u64) {
    let (r, f) = (spec.ring_bits(), spec.frac_bits);
    let mut sv = s;
    if faults.bits_follow_key {
        if let Some((g, j)) = faults.shift_alpha {
            if g == gate {
                // Bits of `r_full - j 2^F (mod 2^R)`, the mask a key at `alpha + j` belongs to; wrap kept.
                let mask = (1u64 << r) - 1;
                let low = ((s & mask) + (1u64 << r) - (((j as u64) << f) & mask)) & mask;
                sv = (s & !mask) | low;
            }
        }
    }
    if spec.payload_len == 1 && !faults.legacy_scalar_output {
        if let Some((g, d)) = faults.scalar_r_low_delta {
            if g == gate {
                // Shift only the low `F` bits (mod 2^F), so `W` is unchanged and only the tie can catch it.
                let low = (1u64 << spec.frac_bits) - 1;
                sv = (sv & !low) | ((sv + d) & low);
            }
        }
    }
    let mut bits: Vec<u64> = (0..r + 2).map(|i| (sv >> i) & 1).collect();
    let mut payload_r_low = r_low;
    if let Some((g, i)) = faults.flip_bit {
        if g == gate {
            bits[i] ^= 1;
        }
    }
    if let Some((g, j)) = faults.nonbit_shift {
        if g == gate {
            // Make `prod_t (1 + b_{F+t} (nu_t - 1))` equal `omega^{alpha + j}` by moving only `b_F` off {0, 1},
            // and restore the tie through `b_0` (coefficient 1).
            let nu0 = omega_inv_pow2(spec.k_bits)[0];
            let factor0 = if bits[f] == 1 { nu0 } else { 1 };
            let target = fp61_mul(factor0, fp61_pow(fp61_root_of_unity(spec.k_bits), j as u64));
            let inv = fp61_pow(fp61_sub(nu0, 1), crate::field61::P61 - 2);
            let new_bf = fp61_mul(fp61_sub(target, 1), inv);
            let delta = fp61_mul(fp61_sub(new_bf, bits[f]), 1u64 << f);
            bits[f] = new_bf;
            bits[0] = fp61_sub(bits[0], delta);
            payload_r_low = fp61_sub(r_low, delta);
        }
    }
    (bits, payload_r_low)
}

/// Steps 1-4 for one gate. `r_auth` and `carries` are the wires' authenticated mask parts and carries (in
/// `[c, a, b]` order), `r_sum` the integer `r_a + r_b + r_c` the dealer used, `key_alpha` and `payload_r_low` the
/// index and `r_low` of the keys it generated (used only by the legacy dealer-dealt `W`).
#[allow(clippy::too_many_arguments)]
pub(crate) fn bind_prepare(
    ctx: &SpdzLayerContext, auth: &DrawRange, k: u64, spec: &BindSpec, gate: usize, faults: &FaultInjection,
    r_auth: [AuthShare3; 3], carries: [AuthShare3; 3], r_sum: u64, r_low: u64, key_alpha: usize, payload_r_low: u64,
) -> BindPrep {
    let mut m = GateMpc::new(ctx, auth, k);
    let l = spec.payload_len;
    let mut flags = BindFlags::default();
    if faults.legacy_dealer_w {
        // 302a43b: `W_m` supplied by the key dealer, here as its own input matching the key it generated.
        let w0 = fp61_pow(fp61_root_of_unity(spec.k_bits), key_alpha as u64);
        let mut w = Vec::with_capacity(l);
        let mut v = w0;
        for _ in 0..l {
            w.push(m.input(v));
            v = fp61_mul(v, payload_r_low);
        }
        let r_low = m.input(payload_r_low);
        return BindPrep { k, j: m.j, zs: m.zs, w, r_low, flags };
    }
    let f = spec.frac_bits;
    let (bits_v, _) = dealer_bits(spec, gate, r_sum, r_low, faults);
    let bits: Vec<AuthShare3> = bits_v.iter().map(|&b| m.input(b)).collect();
    if !faults.skip_square_check {
        for &b in bits.iter().chain(carries.iter()) {
            flags.square_failed |= !m.square_check(b);
        }
    }
    if !faults.skip_mask_tie {
        let mut acc = r_auth[0].add(r_auth[1]).add(r_auth[2]).scale(crate::field61::P61 - 1);
        // `bits[R]`, `bits[R + 1]` are `w_0, w_1`: weight `2^i` throughout.
        for (i, &b) in bits.iter().enumerate() {
            acc = acc.add(b.scale(1u64 << i));
        }
        flags.tie_failed = !m.zero_check(acc);
    }
    let nus = omega_inv_pow2(spec.k_bits);
    let factor = |m: &GateMpc, t: usize| bits[f + t].scale(fp61_sub(nus[t], 1)).add_public(1, m.ctx.alpha_shares());
    let mut w0 = factor(&m, 0);
    for t in 1..spec.k_bits {
        let ft = factor(&m, t);
        w0 = m.mul(w0, ft);
    }
    let zero = AuthShare3 { val: [0; 3], mac: [crate::field61::B61Ext5::ZERO; 3] };
    let rl = bits[..f].iter().enumerate().fold(zero, |acc, (i, b)| acc.add(b.scale(1u64 << i)));
    let mut w = vec![w0];
    for _ in 1..l {
        let prev = *w.last().unwrap();
        w.push(m.mul(prev, rl));
    }
    BindPrep { k, j: m.j, zs: m.zs, w, r_low: rl, flags }
}

/// Step 5: the evaluators input `A^{(m)}_a`, `A^{(m)}_b` (`a_shares[m]`); returns the gate's zero checks and flags.
pub(crate) fn bind_finish(ctx: &SpdzLayerContext, auth: &DrawRange, prep: &BindPrep, a_shares: &[(u64, u64)], faults: &FaultInjection) -> (Vec<AuthShare3>, BindFlags) {
    let mut m = GateMpc { ctx, auth, k: prep.k, j: prep.j, zs: prep.zs.clone(), lie: None };
    let flags = bind_inputs(&mut m, prep, a_shares, faults);
    (m.zs, flags)
}

fn bind_inputs(m: &mut GateMpc, prep: &BindPrep, a_shares: &[(u64, u64)], faults: &FaultInjection) -> BindFlags {
    let mut flags = prep.flags;
    assert_eq!(a_shares.len(), prep.w.len());
    for (&(aa, ab), &w) in a_shares.iter().zip(&prep.w) {
        let (ia, ib) = (m.input(aa), m.input(ab));
        if !faults.skip_mask_binding {
            flags.binding_failed |= !m.zero_check(ia.add(ib).sub(w));
        }
    }
    flags
}

/// Step 5, then step 6 for a scalar gate: the evaluators input their shares `(c_{j,a}, c_{j,b})` of the bucket's
/// polynomial coefficients (their `DPF`-rotated table dot products), and the MPC evaluates
/// `[y] = sum_j [c_j] (hat_low - [r_low])^j` by Horner with `P`'s Beaver triples, then re-shares it to the
/// evaluators through the opening of `y - rho`. Returns the zero checks, the flags and the output shares (`0` for
/// the key dealer).
#[allow(clippy::too_many_arguments)]
pub(crate) fn bind_finish_scalar_output(
    ctx: &SpdzLayerContext, auth: &DrawRange, prep: &BindPrep, a_shares: &[(u64, u64)], coeffs: &[(u64, u64)], key_evaluations: (&[u64], &[u64]), columns: &[&[u64]], hat_top: usize, hat_low: u64, gate: usize,
    faults: &FaultInjection,
) -> (Vec<AuthShare3>, BindFlags, [u64; 3]) {
    let mut m = GateMpc { ctx, auth, k: prep.k, j: prep.j, zs: prep.zs.clone(), lie: None };
    let mut flags = bind_inputs(&mut m, prep, a_shares, faults);
    assert_eq!(coeffs.len(), columns.len());
    let c: Vec<_> = coeffs.iter().enumerate().map(|(j, &(mut ca, cb))| {
        if let Some((g, column, delta)) = faults.coefficient_delta {
            if (g, column) == (gate, j) { ca = fp61_add(ca, crate::field61::fp61_reduce_u64(delta)); }
        }
        m.input(ca).add(m.input(cb))
    }).collect();
    // The issuer can evaluate both keys at deal time. Only the two arrays of private tag shares
    // cross to the evaluators, who separately compute their rotated dot products online.
    let (va, vb) = key_evaluations;
    let seed = auth.bytes::<32>(b"dark-nonlin/coefficient-tag-pads/v1", prep.k);
    let mut pads = vec![0u8; 2 * 16 * va.len()];
    crate::turboshake::turboshake256(&seed, 0x1f, &mut pads);
    let horner_draw = m.j;
    // Reserve the upper half of the subdraw space for coefficient verification.
    assert!(m.j < (1 << 15) - 16);
    m.j = 1 << 15;
    for (trial, randomness) in pads.chunks_exact(16 * va.len()).enumerate() {
        let (key_wire, key) = ctx.dealer_auth_random_at(auth, b"dark-nonlin/coefficient-tag-key/v1", prep.k, trial as u32);
        let ta: Vec<_> = randomness.chunks_exact(16).map(|b| crate::field61::fp61_reduce128(u128::from_le_bytes(b.try_into().unwrap()))).collect();
        let tb: Vec<_> = va.iter().zip(vb).zip(&ta).map(|((&a, &b), &pad)| fp61_sub(fp61_mul(key, fp61_add(a, b)), pad)).collect();
        for (&coefficient, &column) in c.iter().zip(columns) {
            let tag_a = m.input(crate::field61::fp61_dot_rot(&ta, column, hat_top));
            let tag_b = m.input(crate::field61::fp61_dot_rot(&tb, column, hat_top));
            let product = m.mul(key_wire, coefficient);
            flags.binding_failed |= !m.zero_check(tag_a.add(tag_b).sub(product));
        }
    }
    m.j = horner_draw;
    let dx = prep.r_low.scale(crate::field61::P61 - 1).add_public(hat_low, ctx.alpha_shares());
    let mut acc = *c.last().unwrap();
    for (t, &cj) in c.iter().rev().skip(1).enumerate() {
        if t == 0 {
            if let Some((g, d)) = faults.output_triple_delta {
                if g == gate {
                    m.lie = Some(crate::field61::fp61_reduce_u64(d));
                }
            }
        }
        acc = m.mul(acc, dx).add(cj);
    }
    let (c_p, a_p, b_p) = (gate % 3, (gate + 1) % 3, (gate + 2) % 3); // the key dealer's slot `c_p` stays 0
    if faults.legacy_output_shares {
        // e86b0d7: the value shares of `[y]` leave the MPC without their MACs, the key dealer's included.
        let mut y = acc.val;
        if let Some((g, d)) = faults.output_share_delta {
            if g == gate {
                y[c_p] = fp61_add(y[c_p], crate::field61::fp61_reduce_u64(d));
            }
        }
        return (m.zs, flags, y);
    }
    // Re-share `[y]` to the evaluators: `P` deals `[rho]` and `rho_a` to `a`, `rho_b = rho - rho_a` to `b`; the MPC
    // opens `y - rho` (a MAC-checked opening, uniform), `a` outputs `(y - rho) + rho_a`, `b` outputs `rho_b`, and the
    // key dealer's output share is `0`. The dealer's only handle is its share of that opening.
    let j = m.next();
    let (rho_sh, rho) = ctx.dealer_auth_random_at(auth, b"dark-nonlin/bind/out-mask", m.k, j);
    let rho_a = auth.fp61_at::<1>(b"dark-nonlin/bind/out-mask-a", m.k, j)[0];
    if let Some((g, d)) = faults.output_share_delta {
        if g == gate {
            m.lie = Some(crate::field61::fp61_reduce_u64(d));
        }
    }
    let opened = m.open(acc.sub(rho_sh));
    let mut y = [0u64; 3];
    y[a_p] = fp61_add(opened, rho_a);
    y[b_p] = fp61_sub(rho, rho_a);
    (m.zs, flags, y)
}
