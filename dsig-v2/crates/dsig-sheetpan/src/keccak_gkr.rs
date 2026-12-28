//! In-circuit verifier of the parent's `TurboShake12` Keccak GKR (the RMFE-packed layers of
//! [`dsig_keccak_gkr`], verified one layer at a time as [`dsig_keccak_gkr::verify_layer`] does).
//!
//! Two [`RowBinExtRegion`]s share the `keccak_gkr` segment (`32` lanes of `512` slots); both run one
//! lane per GKR layer (`l in 0..12`, GKR layer `12 - l`), so every row is one SIMD constraint over
//! the twelve layers, and each starts with its SSA rows (row `i` writes slot `i`) so the unified
//! verifier collapses their `C` side into one `eq_shifted_range`:
//!
//! * `KA` (lanes `0..12`) evaluates the transposed linear map: `W_l = sum_u K_l[u] eq(UX, u)`,
//!   `K_l = L^T (eq(X) + beta eq(X)∘prev1 + beta^2 eq(X)∘prev2)` with `X = rho_x` of layer `l` and
//!   `UX = rho_x` of layer `l + 1` (the input reduction's position point for `l = 11`), by the
//!   eq-table factorisation and the Karatsuba rotation correlations; `W_l` is the weight
//!   `w(rho_x)` of layer `l + 1`'s claim, and the row `END_NEXT == W_l * F_(l+1)` is layer
//!   `l + 1`'s final sum-check check (the input reduction's for `l = 11`).
//! * `KB` (lanes `17..29`; lane `16` holds the top claim's `mu` and value, lane `29` the input
//!   reduction's factor) does the rest of layer `l`: the generator check on `s`, the powers
//!   `s^1..s^23`, the RMFE weights `mu' = e(unit_i)(s)` and `kappa = e(1)(s)`, the product
//!   polynomial at `s` (the packs sum-check's initial claim) and its projection against the
//!   incoming claim, `F_l = kappa t0 + (kappa + t1) t2`, the `iota` shift of layer `l + 1`
//!   (`kappa sum_{z in RC} K_l[z]`, from `KA`'s tables through `Shift(-17)` terms) and the next
//!   claim value `t0 + beta t1 + beta^2 t2 + iota`.
//!
//! The sum-checks themselves (packs, positions, input reduction) are `alg_main` chains linked to
//! these lanes; the top layer's `eq` weights and the input reduction's `mu` factor are checked in
//! the `EvalVm`.

use dsig_binfield::BinExt;
use dsig_field::keccak::bitsliced::maps;
use dsig_field::keccak::{PI_SRC, RHO};
use dsig_keccak_gkr::rmfe::{EMBED, EMBED_BITS, PACK, PRODUCT_BITS, PROJECT};
use dsig_slab::SegId;
use dsig_slab::binext_mul::apply_frob;

use crate::structured::RowBinExtRegion;

pub mod packed;

pub const KECCAK_GKR_LAYERS: usize = 12;
/// Round-constant bit positions that are ever set (`RC[i]` has bits only at `2^j - 1`).
pub const KECCAK_RC_BITS: [usize; 7] = [0, 1, 3, 7, 15, 31, 63];

/// The `keccak_gkr` segment's verifier regions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeccakGkrLayout {
    pub seg: SegId,
}

/// The values one layer's lanes take as inputs (everything else they compute).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeccakLayerWitness {
    /// The squeezed `s` of the product polynomial.
    pub s: BinExt,
    /// The product polynomial's `47` coefficients.
    pub product: Vec<BinExt>,
    /// `(t0, t1, t2)`.
    pub values: [BinExt; 3],
    /// The position challenges `rho_x` of this layer.
    pub rho_x: [BinExt; 11],
    /// The position point of the next claim: the next layer's `rho_x`, or the input reduction's
    /// first `11` challenges.
    pub next_rho_x: [BinExt; 11],
    pub beta: BinExt,
    /// The final value of the next layer's position sum-check (of the input reduction for the last).
    pub end_next: BinExt,
    /// The round constant of the next layer (`0` for the last).
    pub rc_next: u64,
}

/// What one layer's lanes compute that other parts of the circuit consume.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeccakLayerOutput {
    /// `e(unit_i)(s)`: the next claim's `mu`.
    pub mu: [BinExt; PACK],
    /// The next claim's value with its `iota` shift (`t0 + beta t1 + beta^2 t2 + iota`).
    pub v_next: BinExt,
    /// `kappa t0 + (kappa + t1) t2`.
    pub f: BinExt,
    /// The product polynomial at `s`: the packs sum-check's initial claim.
    pub u_at_s: BinExt,
    /// `w(rho_x)` of the next claim.
    pub w_next: BinExt,
}

impl KeccakGkrLayout {
    pub const LANE_VARS: usize = 5;
    pub const SLOT_VARS: usize = 9;
    /// First lane of `KB`'s layers; `KB_LANE0 - 1` holds the top claim, `KB_LANE0 + 12` the input
    /// reduction's factor.
    pub const KB_LANE0: usize = 17;
    /// Lanes of the segment past the two regions (`512`-slot lanes `12..16`): the co-resident VM.
    pub const VM_LANE_START: usize = 12;
    pub const VM_LANE_END: usize = 16;

    pub const A_IN: usize = 448;
    pub const A_X: usize = Self::A_IN; // 11
    pub const A_UX: usize = Self::A_X + 11; // 11
    pub const A_BETA: usize = Self::A_UX + 11;
    pub const A_END_NEXT: usize = Self::A_BETA + 1;
    /// Lane `0` only: `nz_bit` (`0` at genesis).
    pub const A_NZ: usize = Self::A_END_NEXT + 1;
    pub const NZ_LANE: usize = 0;

    pub const B_IN: usize = 432;
    pub const B_S: usize = Self::B_IN;
    pub const B_INV64: usize = Self::B_S + 1;
    pub const B_INV160: usize = Self::B_INV64 + 1;
    pub const B_U: usize = Self::B_INV160 + 1; // 47
    pub const B_T: usize = Self::B_U + PRODUCT_BITS; // 3
    pub const B_RC: usize = Self::B_T + 3; // 7
    pub const B_MU: usize = Self::B_RC + 7; // 16
    pub const B_V: usize = Self::B_MU + PACK;
    pub const B_F: usize = Self::B_V + 1;
    pub const B_UEVAL: usize = Self::B_F + 1;

    /// Word offset inside the segment of `(lane, slot)`.
    #[inline]
    pub fn slot_word_off(lane: usize, slot: usize) -> usize {
        ((lane << Self::SLOT_VARS) | slot) * 8
    }

    /// `KB` lane of layer `l` (`l = -1` is the top claim, `l = 12` the input reduction).
    #[inline]
    pub fn kb_lane(l: usize) -> usize {
        Self::KB_LANE0 + l
    }

    /// The two regions, empty, with their tail ranges.
    pub fn regions(&self) -> (RowBinExtRegion, RowBinExtRegion) {
        let mut ka = RowBinExtRegion::new(self.seg, Self::LANE_VARS, Self::SLOT_VARS);
        ka.min_row_vars = Self::SLOT_VARS;
        ka.tail_lane_start = 0;
        ka.tail_lane_end = KECCAK_GKR_LAYERS;
        let mut kb = RowBinExtRegion::new(self.seg, Self::LANE_VARS, Self::SLOT_VARS);
        kb.min_row_vars = Self::SLOT_VARS;
        kb.tail_lane_start = Self::KB_LANE0 - 1;
        kb.tail_lane_end = Self::KB_LANE0 + KECCAK_GKR_LAYERS + 1;
        (ka, kb)
    }

    /// Both regions' rows, `Dsig.Sheetpan.KeccakRows.layerRowsA` and `layerRowsB`: one row for the twelve layers.
    pub fn emit_rows(&self, ka: &mut RowBinExtRegion, kb: &mut RowBinExtRegion) {
        assert!(ka.rows.is_empty() && kb.rows.is_empty(), "the Keccak GKR regions start with their SSA rows");
        crate::lean_piece::keccak_layers(ka, kb).expect("Dsig.Sheetpan.KeccakRows.layerRowsA and layerRowsB");
    }

    /// Fill both regions for all twelve layers. `top_mu` and `top_value` are the top claim's `mu`
    /// (an `eq` table) and value with its `iota` shift; `f_in` is the input reduction's factor
    /// `mu~(rho) * below`. Returns each layer's outputs.
    pub fn fill(
        &self,
        words: &mut [u64],
        nz_bit: BinExt,
        top_mu: &[BinExt; PACK],
        top_value: BinExt,
        f_in: BinExt,
        layers: &[KeccakLayerWitness; KECCAK_GKR_LAYERS],
    ) -> [KeccakLayerOutput; KECCAK_GKR_LAYERS] {
        let first = self.start_layers(words, layers);
        self.finish_layers(words, nz_bit, (top_mu, top_value, f_in), layers, &first)
    }

    // Each layer's F feeds the previous layer's KA lane. The first pass
    // also produces U(s) and mu so a caller can fill the chains between
    // passes. None of the layer outputs depend on the boundary or ends.
    fn start_layers(
        &self,
        words: &mut [u64],
        layers: &[KeccakLayerWitness; KECCAK_GKR_LAYERS],
    ) -> [KeccakLayerOutput; KECCAK_GKR_LAYERS] {
        Self::run_layers(words, &[BinExt::ZERO; PACK], layers, |_| BinExt::ZERO)
    }

    fn finish_layers(
        &self,
        words: &mut [u64],
        nz_bit: BinExt,
        (top_mu, top_value, f_in): (&[BinExt; PACK], BinExt, BinExt),
        layers: &[KeccakLayerWitness; KECCAK_GKR_LAYERS],
        first: &[KeccakLayerOutput; KECCAK_GKR_LAYERS],
    ) -> [KeccakLayerOutput; KECCAK_GKR_LAYERS] {
        let sv = Self::SLOT_VARS;
        RowBinExtRegion::write_slot(words, sv, Self::NZ_LANE, Self::A_NZ, nz_bit);
        let top = Self::kb_lane(0) - 1;
        for (i, &m) in top_mu.iter().enumerate() {
            RowBinExtRegion::write_slot(words, sv, top, Self::B_MU + i, m);
        }
        RowBinExtRegion::write_slot(words, sv, top, Self::B_V, top_value);
        RowBinExtRegion::write_slot(words, sv, Self::kb_lane(KECCAK_GKR_LAYERS), Self::B_F, f_in);

        Self::run_layers(words, top_mu, layers, |l| {
            if l + 1 < KECCAK_GKR_LAYERS { first[l + 1].f } else { f_in }
        })
    }

    fn run_layers(
        words: &mut [u64],
        top_mu: &[BinExt; PACK],
        layers: &[KeccakLayerWitness; KECCAK_GKR_LAYERS],
        f_next: impl Fn(usize) -> BinExt,
    ) -> [KeccakLayerOutput; KECCAK_GKR_LAYERS] {
        let mut mu_in = *top_mu;
        core::array::from_fn(|l| {
            let inp = LayerInputs::of(&layers[l], &mu_in, f_next(l));
            let mut p = Prog { words: &mut *words, lane: [l, Self::kb_lane(l)], next: [0; 2] };
            let out = layer_program(&mut p, &inp);
            mu_in = out.mu;
            out
        })
    }
}

// ------------------------------------------------------------------------------------------------
// The witness of one layer. The rows are `Dsig.Sheetpan.KeccakRows.layerA` and `layerB`; this program
// makes their products in the same order, so its `i`-th product is the value of slot `i`.
// ------------------------------------------------------------------------------------------------

const KA: usize = 0;
const KB: usize = 1;
const SSA_CAP: [usize; 2] = [KeccakGkrLayout::A_IN, KeccakGkrLayout::B_IN];

fn sum<'a>(it: impl IntoIterator<Item = &'a BinExt>) -> BinExt {
    it.into_iter().fold(BinExt::ZERO, |a, &b| a ^ b)
}

struct Prog<'w> {
    words: &'w mut [u64],
    lane: [usize; 2],
    next: [usize; 2],
}

impl Prog<'_> {
    fn write(&mut self, r: usize, slot: usize, v: BinExt) {
        RowBinExtRegion::write_slot(self.words, KeccakGkrLayout::SLOT_VARS, self.lane[r], slot, v);
    }

    fn input(&mut self, r: usize, slot: usize, v: BinExt) -> BinExt {
        self.write(r, slot, v);
        v
    }

    /// The next product row of region `r`: `x * y` into the slot of the row's number.
    fn mul(&mut self, r: usize, x: BinExt, y: BinExt) -> BinExt {
        let s = self.next[r];
        assert!(s < SSA_CAP[r], "Keccak GKR region {r}: SSA slot overflow at {s}");
        self.next[r] += 1;
        let v = x * y;
        self.write(r, s, v);
        v
    }

    /// `KeccakRows.copy`: a form copied into the next product slot.
    fn copy(&mut self, r: usize, x: BinExt) -> BinExt {
        self.mul(r, x, BinExt::ONE)
    }
}

/// Inputs of one run of [`layer_program`].
struct LayerInputs {
    s: BinExt,
    inv64: BinExt,
    inv160: BinExt,
    product: [BinExt; PRODUCT_BITS],
    values: [BinExt; 3],
    rc_next: u64,
    rho_x: [BinExt; 11],
    next_rho_x: [BinExt; 11],
    beta: BinExt,
    end_next: BinExt,
    mu_in: [BinExt; PACK],
    f_next: BinExt,
}

impl LayerInputs {
    fn of(w: &KeccakLayerWitness, mu_in: &[BinExt; PACK], f_next: BinExt) -> Self {
        let mut product = [BinExt::ZERO; PRODUCT_BITS];
        for (d, &c) in product.iter_mut().zip(&w.product) {
            *d = c;
        }
        Self {
            s: w.s,
            inv64: (w.s ^ w.s.frobenius(1)).inverse(),
            inv160: (w.s ^ apply_frob(w.s, 160)).inverse(),
            product,
            values: w.values,
            rc_next: w.rc_next,
            rho_x: w.rho_x,
            next_rho_x: w.next_rho_x,
            beta: w.beta,
            end_next: w.end_next,
            mu_in: *mu_in,
            f_next,
        }
    }
}

type L = KeccakGkrLayout;

/// One layer's values in its `KA` and `KB` lanes.
fn layer_program(p: &mut Prog<'_>, inp: &LayerInputs) -> KeccakLayerOutput {
    // KB (`KeccakRows.layerB`): `s`, its powers, the RMFE weights, the product polynomial at `s`, `F`.
    let s = p.input(KB, L::B_S, inp.s);
    let inv64 = p.input(KB, L::B_INV64, inp.inv64);
    let inv160 = p.input(KB, L::B_INV160, inp.inv160);
    let u: Vec<BinExt> = (0..PRODUCT_BITS).map(|c| p.input(KB, L::B_U + c, inp.product[c])).collect();
    let t: [BinExt; 3] = core::array::from_fn(|i| p.input(KB, L::B_T + i, inp.values[i]));
    let rc: [BinExt; 7] = core::array::from_fn(|k| {
        let bit = (inp.rc_next >> KECCAK_RC_BITS[k]) & 1 == 1;
        p.input(KB, L::B_RC + k, BinExt::from_bit(bit))
    });
    p.mul(KB, s ^ apply_frob(s, 64), inv64);
    p.mul(KB, s ^ apply_frob(s, 160), inv160);

    // `KeccakRows.powers`: an odd power is a product; an even one squares its half, which is copied
    // first when it is itself a square (`b / 2` even).
    let mut pw: Vec<BinExt> = vec![BinExt::ONE, s];
    for b in 2..EMBED_BITS {
        let next = if b % 2 == 1 {
            p.mul(KB, s, pw[b - 1])
        } else {
            let half = pw[b / 2];
            let base = if (b / 2) % 2 == 0 { p.copy(KB, half) } else { half };
            apply_frob(base, 1)
        };
        pw.push(next);
    }
    let embed_at = |mask: u32| sum((0..EMBED_BITS).filter(|b| mask >> b & 1 == 1).map(|b| &pw[b]));
    let kappa = embed_at(EMBED.iter().fold(0, |a, &e| a ^ e));
    let mut h = u[PRODUCT_BITS - 1];
    for c in (0..PRODUCT_BITS - 1).rev() {
        h = p.mul(KB, h, s) ^ u[c];
    }
    let f_a = p.mul(KB, kappa, t[0]);
    let f_b = p.mul(KB, kappa ^ t[1], t[2]);

    // KA (`KeccakRows.layerA`): the transposed linear map's weight `W = <K(X, beta), eq(UX)>`.
    let x: [BinExt; 11] = core::array::from_fn(|i| p.input(KA, L::A_X + i, inp.rho_x[i]));
    let ux: [BinExt; 11] = core::array::from_fn(|i| p.input(KA, L::A_UX + i, inp.next_rho_x[i]));
    let beta = p.input(KA, L::A_BETA, inp.beta);
    p.input(KA, L::A_END_NEXT, inp.end_next);
    let wiring = wiring_weight(p, &x, &ux, beta);
    p.mul(KA, wiring.w, inp.f_next);

    // KB (`KeccakRows.constantWeights`): `K[z]` at the bits a round constant may have.
    let m = maps();
    let mut b_of_t = [0usize; 1600];
    for b in 0..1600 {
        b_of_t[m.rho_pi_src[b] as usize] = b;
    }
    let mut ex_cache: Vec<Option<BinExt>> = vec![None; 64];
    let mut prod_cache: std::collections::BTreeMap<(usize, usize), BinExt> = std::collections::BTreeMap::new();
    let mut y_k: Vec<BinExt> = Vec::with_capacity(7);
    for &z in &KECCAK_RC_BITS {
        let mut ts = vec![z];
        for y in 0..5 {
            ts.push(64 * (1 + 5 * y) + z);
            ts.push(64 * (4 + 5 * y) + (z + 1) % 64);
        }
        let mut k = BinExt::ZERO;
        for t_pos in ts {
            let b = b_of_t[t_pos];
            let (lane, zz) = (b / 64, b % 64);
            if !prod_cache.contains_key(&(lane, zz)) {
                let e = match ex_cache[zz] {
                    Some(e) => e,
                    None => {
                        let e = p.mul(KB, wiring.x_lo[zz & 7], wiring.x_hi[zz >> 3]);
                        ex_cache[zz] = Some(e);
                        e
                    }
                };
                let prod = p.mul(KB, wiring.wb_lane[lane], e);
                prod_cache.insert((lane, zz), prod);
            }
            k ^= prod_cache[&(lane, zz)];
        }
        y_k.push(k);
    }
    let r_terms: Vec<BinExt> = (0..7).map(|k| p.mul(KB, rc[k], y_k[k])).collect();
    let v1 = p.mul(KB, beta, t[1]);
    let v2 = p.mul(KB, apply_frob(beta, 1), t[2]);
    let v3 = p.mul(KB, kappa, sum(&r_terms));
    for i in 0..PACK {
        let ui = sum((0..PRODUCT_BITS).filter(|c| PROJECT[i] >> c & 1 == 1).map(|c| &u[c]));
        p.mul(KB, inp.mu_in[i], ui);
    }

    // The fixed outputs.
    let mu: [BinExt; PACK] = core::array::from_fn(|i| embed_at(EMBED[i]));
    for (i, &m) in mu.iter().enumerate() {
        p.write(KB, L::B_MU + i, m);
    }
    let v_next = t[0] ^ v1 ^ v2 ^ v3;
    let f = f_a ^ f_b;
    p.write(KB, L::B_V, v_next);
    p.write(KB, L::B_F, f);
    p.write(KB, L::B_UEVAL, h);

    KeccakLayerOutput { mu, v_next, f, u_at_s: h, w_next: wiring.w }
}

struct Wiring {
    /// `W = sum_u K[u] eq(UX, u)`.
    w: BinExt,
    /// `eq(X[0..3])`, `eq(X[3..6])`.
    x_lo: [BinExt; 8],
    x_hi: [BinExt; 8],
    /// `eq(X)` on lane `b` plus `beta` and `beta^2` times it on the `chi` input shifts.
    wb_lane: [BinExt; 25],
}

/// `KeccakRows.eq3`: the equality table of three variables.
fn eq3(p: &mut Prog<'_>, v: [BinExt; 3]) -> [BinExt; 8] {
    let m01 = p.mul(KA, v[0], v[1]);
    let e2 = [BinExt::ONE ^ v[0] ^ v[1] ^ m01, v[0] ^ m01, v[1] ^ m01, m01];
    let hi: [BinExt; 4] = core::array::from_fn(|i| p.mul(KA, e2[i], v[2]));
    core::array::from_fn(|i| if i < 4 { e2[i] ^ hi[i] } else { hi[i - 4] })
}

/// `KeccakRows.eq25`: the equality table of five variables at the `25` lanes.
fn eq25(p: &mut Prog<'_>, v: [BinExt; 5]) -> [BinExt; 25] {
    let lo8 = eq3(p, [v[0], v[1], v[2]]);
    let m34 = p.mul(KA, v[3], v[4]);
    let top = [BinExt::ONE ^ v[3] ^ v[4] ^ m34, v[3] ^ m34, v[4] ^ m34, m34];
    core::array::from_fn(|i| p.mul(KA, lo8[i % 8], top[i / 8]))
}

/// `KeccakRows.karatsuba`: the product of two polynomials of `n` coefficients.
fn karatsuba(p: &mut Prog<'_>, a: &[BinExt], b: &[BinExt]) -> Vec<BinExt> {
    let n = a.len();
    if n == 1 {
        return vec![p.mul(KA, a[0], b[0])];
    }
    let h = n / 2;
    let a_sum: Vec<BinExt> = (0..h).map(|i| a[i] ^ a[h + i]).collect();
    let b_sum: Vec<BinExt> = (0..h).map(|i| b[i] ^ b[h + i]).collect();
    let z0 = karatsuba(p, &a[..h], &b[..h]);
    let z2 = karatsuba(p, &a[h..], &b[h..]);
    let z1 = karatsuba(p, &a_sum, &b_sum);
    let mut out = vec![BinExt::ZERO; 2 * n - 1];
    for i in 0..(2 * h - 1) {
        out[i] ^= z0[i];
        out[i + h] ^= z1[i] ^ z0[i] ^ z2[i];
        out[i + 2 * h] ^= z2[i];
    }
    out
}

fn keccak_used_rotations() -> Vec<usize> {
    let mut used = [false; 64];
    for &rot in &RHO {
        let r = rot as usize;
        used[r] = true;
        used[(r + 1) & 63] = true;
    }
    (0..64).filter(|&r| used[r]).collect()
}

/// `KeccakRows.wiring`: `W = sum_u K[u] eq(UX, u)` with `K = L^T (eq(X) + beta eq(X)∘prev1 + beta^2
/// eq(X)∘prev2)`, the rotations of `rho` as correlations of `x_lo (x) x_hi` with `u_lo (x) u_hi`.
fn wiring_weight(p: &mut Prog<'_>, x: &[BinExt; 11], ux: &[BinExt; 11], beta: BinExt) -> Wiring {
    let x_lo = eq3(p, [x[0], x[1], x[2]]);
    let x_hi = eq3(p, [x[3], x[4], x[5]]);
    let u_lo = eq3(p, [ux[0], ux[1], ux[2]]);
    let u_hi = eq3(p, [ux[3], ux[4], ux[5]]);
    let u_lo_rev: Vec<BinExt> = (0..8).map(|i| u_lo[7 - i]).collect();
    let u_hi_rev: Vec<BinExt> = (0..8).map(|i| u_hi[7 - i]).collect();
    let c_lo_raw = karatsuba(p, &x_lo, &u_lo_rev);
    let c_hi_raw = karatsuba(p, &x_hi, &u_hi_rev);
    let c_lo: Vec<BinExt> = c_lo_raw.iter().map(|&c| p.copy(KA, c)).collect();
    let c_hi: Vec<BinExt> = c_hi_raw.iter().map(|&c| p.copy(KA, c)).collect();
    let hi_rot: [BinExt; 8] = core::array::from_fn(|r| if r == 0 { c_hi[7] } else { c_hi[7 + r] ^ c_hi[r - 1] });

    let e_lane_x = eq25(p, [x[6], x[7], x[8], x[9], x[10]]);
    let e_lane_u = eq25(p, [ux[6], ux[7], ux[8], ux[9], ux[10]]);
    let c_u: [BinExt; 5] = core::array::from_fn(|c| {
        let s = e_lane_u[c] ^ e_lane_u[c + 5] ^ e_lane_u[c + 10] ^ e_lane_u[c + 15] ^ e_lane_u[c + 20];
        p.copy(KA, s)
    });
    let mut z_shift = [BinExt::ZERO; 64];
    for r in keccak_used_rotations() {
        let (r_lo, r_hi) = (r & 7, r >> 3);
        let p0 = p.mul(KA, c_lo[7 + r_lo], hi_rot[r_hi]);
        z_shift[r] = if r_lo == 0 { p0 } else { p0 ^ p.mul(KA, c_lo[r_lo - 1], hi_rot[(r_hi + 1) & 7]) };
    }
    let t_vec: Vec<BinExt> = (0..25usize)
        .map(|src| {
            let col = src % 5;
            let rot = RHO[src] as usize;
            let p0 = p.mul(KA, e_lane_u[src] ^ c_u[(col + 4) % 5], z_shift[rot]);
            p0 ^ p.mul(KA, c_u[(col + 1) % 5], z_shift[(rot + 1) & 63])
        })
        .collect();
    let eg1: Vec<BinExt> = (0..25).map(|i| p.mul(KA, beta, e_lane_x[i])).collect();
    let eg2: Vec<BinExt> = (0..25).map(|i| p.mul(KA, apply_frob(beta, 1), e_lane_x[i])).collect();
    let wb_lane: [BinExt; 25] = core::array::from_fn(|b| {
        let (col, row) = (b % 5, b / 5);
        e_lane_x[b] ^ eg1[(col + 4) % 5 + 5 * row] ^ eg2[(col + 3) % 5 + 5 * row]
    });
    let prods: Vec<BinExt> = (0..25).map(|b| p.mul(KA, wb_lane[b], t_vec[PI_SRC[b]])).collect();
    Wiring { w: sum(&prods), x_lo, x_hi, wb_lane }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::BinTranscript;
    use dsig_binfield::poly::eq_table;
    use dsig_keccak_gkr::{Claim, LayerProof, Shape, Variant};
    use dsig_slab::Layout;

    fn eq_state(r: &[BinExt]) -> Vec<BinExt> {
        let mut e = eq_table(r);
        e.truncate(1600);
        e
    }

    fn dot(a: &[BinExt], b: &[BinExt]) -> BinExt {
        a.iter().zip(b).fold(BinExt::ZERO, |acc, (&x, &y)| acc ^ x * y)
    }

    /// One layer as the circuit sees it: the claim point it starts from, its messages, its draws,
    /// and the native verifier's next claim (`None` once it has refused a layer).
    struct Layer {
        point: Vec<BinExt>,
        s: BinExt,
        rho_y: Vec<BinExt>,
        rho_x: Vec<BinExt>,
        beta: BinExt,
        proof: LayerProof,
        next: Option<Claim>,
    }

    /// The transcript draws of one layer (what `verify_layer` squeezes), and the transcript after it.
    fn draws(lp: &LayerProof, y_vars: usize, t: &BinTranscript) -> (BinExt, Vec<BinExt>, Vec<BinExt>, BinExt, BinTranscript) {
        let mut t = t.clone();
        t.absorb_ext(b"keccak-gkr/product", &lp.product);
        let s = loop {
            let s = t.challenge_ext();
            if dsig_keccak_gkr::generates(s) {
                break s;
            }
        };
        let mut rho_y = Vec::new();
        for c in lp.packs.chunks_exact(2).take(y_vars) {
            t.absorb_ext(b"keccak-gkr/pack", c);
            rho_y.push(t.challenge_ext());
        }
        let mut rho_x = Vec::new();
        for c in lp.positions.chunks_exact(3) {
            t.absorb_ext(b"keccak-gkr/position", c);
            rho_x.push(t.challenge_ext());
        }
        t.absorb_ext(b"keccak-gkr/values", &lp.values);
        let beta = t.challenge_ext();
        (s, rho_y, rho_x, beta, t)
    }

    struct Fixture {
        shape: Shape,
        r0: Vec<BinExt>,
        top: BinExt,
        layers: Vec<LayerProof>,
        bottom: Vec<BinExt>,
        below: BinExt,
        t: BinTranscript,
    }

    fn fixture(instances: usize) -> Fixture {
        let mut rng = dsig_field::rng::SplitMix64::new(0x6b67);
        let states: Vec<[u64; 25]> = (0..instances).map(|_| [(); 25].map(|_| rng.next_u64())).collect();
        let (_b, proof) = dsig_keccak_gkr::prove(Variant::TurboShake12, b"st", &states, &mut BinTranscript::new(b"kgkr"));
        let mut t = BinTranscript::new(b"kgkr");
        dsig_keccak_gkr::verify(Variant::TurboShake12, instances, b"st", &proof, &mut t.clone()).expect("honest proof");
        let log = instances.trailing_zeros() as usize;
        t.absorb_small(b"keccak-bin-gkr/params", &[1u8, log as u8]);
        t.absorb_header(b"keccak-bin-gkr/statement-boundary", b"st");
        let r0 = t.challenge_exts(11 + log);
        t.absorb_ext(b"keccak-gkr/top", proof.top());
        Fixture {
            shape: Shape::new(log, false),
            r0,
            top: proof.top()[0],
            layers: proof.layers().to_vec(),
            bottom: proof.bottom().to_vec(),
            below: proof.below()[0],
            t,
        }
    }

    /// Replay `layers` with the native layer verifier; returns the layers, the first refused one,
    /// and the input reduction's point and final value.
    fn replay(fx: &Fixture, layers: &[LayerProof]) -> (Vec<Layer>, Option<usize>, Vec<BinExt>, BinExt) {
        let mut t = fx.t.clone();
        let mut claim = Some(dsig_keccak_gkr::first_claim(&fx.r0, fx.shape, fx.top));
        let mut point = fx.r0[11 + fx.shape.pack_vars..].to_vec();
        let mut refused = None;
        let mut out = Vec::new();
        for (i, lp) in layers.iter().enumerate() {
            let (s, rho_y, rho_x, beta, t_next) = draws(lp, fx.shape.y_vars, &t);
            let next = claim.take().and_then(|mut c| {
                let l = KECCAK_GKR_LAYERS - i;
                c.value ^= dsig_keccak_gkr::iota_shift(&c, &dsig_keccak_gkr::layer_rcs(Variant::TurboShake12, l));
                dsig_keccak_gkr::verify_layer(fx.shape, &c, lp, &mut t.clone()).ok()
            });
            if next.is_none() && refused.is_none() {
                refused = Some(i);
            }
            out.push(Layer { point, s, rho_y: rho_y.clone(), rho_x, beta, proof: lp.clone(), next: next.clone() });
            claim = next;
            point = rho_y;
            t = t_next;
        }
        // The input reduction (deg-2, `c1 = claim + c2`) from the last layer's claim value.
        let last = &out[KECCAK_GKR_LAYERS - 1];
        let [t0, t1, t2] = last.proof.values;
        let mut v = t0 ^ last.beta * (t1 ^ last.beta * t2);
        let mut rho = Vec::new();
        for c in fx.bottom.chunks_exact(2) {
            let c1 = v ^ c[1];
            t.absorb_ext(b"keccak-gkr/input", c);
            let x = t.challenge_ext();
            v = c[0] ^ x * (c1 ^ x * c[1]);
            rho.push(x);
        }
        (out, refused, rho, v)
    }

    /// The packs (Gruen, `c0 = claim + r (c1 + c2)`) and positions (`c1 = claim + c2 + c3`)
    /// sum-checks from `U(s)`, as the `alg_main` chains compute them.
    fn chains(n: &Layer, u_at_s: BinExt) -> BinExt {
        let mut v = u_at_s;
        for (c, (&r, &x)) in n.proof.packs.chunks_exact(2).zip(n.point.iter().zip(&n.rho_y)) {
            let c0 = v ^ r * (c[0] ^ c[1]);
            v = c0 ^ x * (c[0] ^ x * c[1]);
        }
        for (c, &x) in n.proof.positions.chunks_exact(3).zip(&n.rho_x) {
            let c1 = v ^ c[1] ^ c[2];
            v = c[0] ^ x * (c1 ^ x * (c[1] ^ x * c[2]));
        }
        v
    }

    struct Run {
        /// `(region, lane, row)` of every violated row.
        violations: Vec<(usize, usize, usize)>,
        top_ok: bool,
        out: [KeccakLayerOutput; KECCAK_GKR_LAYERS],
        regions: [RowBinExtRegion; 2],
        words: Vec<u64>,
        layout: Layout,
    }

    fn violations(regions: &[RowBinExtRegion; 2], words: &[u64]) -> Vec<(usize, usize, usize)> {
        let mut out = Vec::new();
        for (r, reg) in regions.iter().enumerate() {
            let rows = reg.violations(words);
            if rows.is_empty() && reg.check_witness(words).is_err() {
                out.push((r, usize::MAX, usize::MAX));
            }
            out.extend(rows.into_iter().map(|(lane, row)| (r, lane, row)));
        }
        out
    }

    /// Fill both regions as the step does and evaluate every row.
    fn circuit(fx: &Fixture, layers: &[Layer], rho_in: &[BinExt], end_in: BinExt) -> Run {
        let layout = Layout::new(&[("kg", 23)]).unwrap();
        let kg = KeccakGkrLayout { seg: layout.id("kg").unwrap() };
        let (mut ka, mut kb) = kg.regions();
        kg.emit_rows(&mut ka, &mut kb);
        let top_mu: [BinExt; PACK] = eq_table(&fx.r0[11..15]).try_into().unwrap();
        let top_claim = dsig_keccak_gkr::first_claim(&fx.r0, fx.shape, fx.top);
        let top_value = fx.top ^ dsig_keccak_gkr::iota_shift(&top_claim, &dsig_keccak_gkr::layer_rcs(Variant::TurboShake12, 12));
        let witness = |ends: &[BinExt; KECCAK_GKR_LAYERS]| -> [KeccakLayerWitness; KECCAK_GKR_LAYERS] {
            core::array::from_fn(|l| {
                let n = &layers[l];
                let last = l + 1 == KECCAK_GKR_LAYERS;
                KeccakLayerWitness {
                    s: n.s,
                    product: n.proof.product.clone(),
                    values: n.proof.values,
                    rho_x: n.rho_x.clone().try_into().unwrap(),
                    next_rho_x: if last { rho_in[..11].try_into().unwrap() } else { layers[l + 1].rho_x.clone().try_into().unwrap() },
                    beta: n.beta,
                    end_next: if last { end_in } else { ends[l + 1] },
                    rc_next: if last { 0 } else { dsig_field::keccak::RC[23 - (l + 1)] },
                }
            })
        };
        let mut words = vec![0u64; layout.words()];
        // The chains start at `U(s)`: one fill to learn it, then the real one.
        let first = kg.fill(&mut words, BinExt::ONE, &top_mu, top_value, BinExt::ZERO, &witness(&[BinExt::ZERO; KECCAK_GKR_LAYERS]));
        let ends: [BinExt; KECCAK_GKR_LAYERS] = core::array::from_fn(|l| chains(&layers[l], first[l].u_at_s));
        let mu_at = dot(&first[KECCAK_GKR_LAYERS - 1].mu, &eq_table(&rho_in[11..15]));
        let out = kg.fill(&mut words, BinExt::ONE, &top_mu, top_value, mu_at * fx.below, &witness(&ends));
        let regions = [ka, kb];
        let violations = violations(&regions, &words);
        // The top layer's end check (the `EvalVm`'s in the step): `END_0 == eq(r0x, rho_x0) * F_0`.
        let top_ok = ends[0] == dot(&eq_state(&fx.r0[..11]), &eq_state(&layers[0].rho_x)) * out[0].f;
        Run { violations, top_ok, out, regions, words, layout }
    }

    #[test]
    fn layers_match_the_native_layer_verifier_and_refuse_tampering() {
        let fx = fixture(64);
        let (layers, refused, rho_in, end_in) = replay(&fx, &fx.layers);
        assert_eq!(refused, None);
        let run = circuit(&fx, &layers, &rho_in, end_in);
        assert!(run.violations.is_empty() && run.top_ok, "an honest proof: {:?}", run.violations);

        // Each layer's lanes compute what `verify_layer` computes.
        for (l, n) in layers.iter().enumerate() {
            let (o, next) = (&run.out[l], n.next.as_ref().unwrap());
            assert_eq!(o.mu.to_vec(), next.mu, "layer {l}: mu");
            let u_at_s = n.proof.product.iter().rev().fold(BinExt::ZERO, |a, &c| a * n.s ^ c);
            assert_eq!(o.u_at_s, u_at_s, "layer {l}: U(s)");
            let last = l + 1 == KECCAK_GKR_LAYERS;
            let iota = if last {
                BinExt::ZERO
            } else {
                dsig_keccak_gkr::iota_shift(next, &dsig_keccak_gkr::layer_rcs(Variant::TurboShake12, KECCAK_GKR_LAYERS - l - 1))
            };
            assert_eq!(o.v_next, next.value ^ iota, "layer {l}: the next claim's value");
            let next_x = if last { rho_in[..11].to_vec() } else { layers[l + 1].rho_x.clone() };
            assert_eq!(o.w_next, dot(&next.weights, &eq_state(&next_x)), "layer {l}: the next claim's w(rho_x)");
        }

        // Both regions proved and verified inside `UnifiedStepCo` (their cross-lane terms included).
        {
            let spec = crate::unified::UnifiedStepSpec {
                word_regions: vec![],
                binext_regions: run.regions.to_vec(),
                link_ranges: vec![],
                link_triples: vec![],
                dynamic_positions: vec![],
                min_link_dims: [0; 3],
                bshout: None,
                ring_frob: None,
                fft_gkr: None,
                transcript: None,
                squeeze: None,
            };
            let target = dsig_binfield::BinTarget::Everyday80;
            let mut rng = dsig_field::rng::XofRng::from_seed([7; 32]);
            let mut tp = BinTranscript::new(b"kg");
            let mut sp = dsig_slab::SlabProver::commit(run.layout.clone(), run.words.clone(), target, dsig_binfield::Destination::Chain, b"kg", &mut tp).unwrap();
            let uni = crate::unified::UnifiedStepCo { spec: &spec, vk_digest: [0x11; 50], dynamic_values: &[], prior_claims: &[], bound: false };
            let proof = sp.run(&uni, &mut rng, &mut tp).unwrap();
            let opening = sp.open(&mut tp).unwrap();
            let mut tv = BinTranscript::new(b"kg");
            let mut sv = dsig_slab::SlabVerifier::new(run.layout.clone(), &opening.commitment, target, dsig_binfield::Destination::Chain, b"kg", &mut tv).unwrap();
            sv.run(&uni, &proof, &mut tv).unwrap();
            sv.finish(&opening, &mut tv).unwrap();
        }

        // The projection row: a claim value the product polynomial does not project to.
        let mut words = run.words.clone();
        let (lane, slot) = (KeccakGkrLayout::kb_lane(KECCAK_GKR_LAYERS - 2), KeccakGkrLayout::B_V);
        let v = RowBinExtRegion::read_slot(&words, KeccakGkrLayout::SLOT_VARS, lane, slot);
        RowBinExtRegion::write_slot(&mut words, KeccakGkrLayout::SLOT_VARS, lane, slot, v ^ BinExt::ONE);
        let projection_row = run.regions[1].rows.len() - 1;
        let bad = violations(&run.regions, &words);
        assert!(bad.contains(&(1, lane + 1, projection_row)), "the projection row refuses: {bad:?}");

        // A changed message of the bottom layer (`l = 11`): refused natively, and in-circuit by that
        // layer's rows (the end check in `KA` lane 10, the projection in `KB` lane 28, the input
        // reduction's end check in `KA` lane 11) and by nothing else.
        let bottom = KECCAK_GKR_LAYERS - 1;
        let lanes = [(0usize, bottom - 1), (0, bottom), (1, KeccakGkrLayout::kb_lane(bottom))];
        let tamper = |what: &str, f: &dyn Fn(&mut LayerProof)| {
            let mut proofs = fx.layers.clone();
            f(&mut proofs[bottom]);
            let (layers, refused, rho_in, end_in) = replay(&fx, &proofs);
            assert_eq!(refused, Some(bottom), "{what}: the native verifier refuses it");
            let run = circuit(&fx, &layers, &rho_in, end_in);
            assert!(run.top_ok, "{what}: the top layer is untouched");
            assert!(!run.violations.is_empty(), "{what}: the circuit accepts it");
            for &(r, lane, row) in &run.violations {
                assert!(lanes.contains(&(r, lane)), "{what}: violation outside the tampered layer: region {r} lane {lane} row {row}");
            }
        };
        tamper("product coefficient", &|lp| lp.product[17] ^= BinExt::ONE);
        tamper("pack round", &|lp| lp.packs[1] ^= BinExt::ONE);
        tamper("position round", &|lp| lp.positions[4] ^= BinExt::ONE);
        tamper("value", &|lp| lp.values[2] ^= BinExt::ONE);
    }
}
