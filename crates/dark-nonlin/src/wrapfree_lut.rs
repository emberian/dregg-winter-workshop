//! The arithmetic core of the wrap-free table gate: a public table read directly at an integer gate value held in
//! `Fp61`, with no truncation first (`lean/Hfhss/WrapFreeLut.lean`).
//!
//! The gate value is `g' = g 2^c + 2^30 in [0, 2^31)`, by `xw_bound` for every `int8` input. The dealer's mask is
//! `r = low + 2^20 mid + 2^32 high` with `low < 2^20`, `mid < 2^12` and `high < 2^29 - 2^22`, so `r <= p - 2`
//! (`mask_le`). The evaluators open `g_hat = (g' + r) mod p`. If `g_hat < 2^31` they retry with a reserve mask: the
//! sum may have wrapped. The mask is uniform on the `p - 1` values `[0, p - 2]`, so the retry probability is
//! `2^31 / (p - 1)` at `g' = 0` and `(2^31 - 1) / (p - 1)` otherwise: within `1 / (p - 1)` of independent of `g'`
//! (`open_injective` plus a count on paper). Otherwise
//! `g_hat = g' + r` (`no_wrap_of_ge`), and [`lut_index`] `= (floor(g_hat / 2^20) - mid) mod 4096` equals
//! `floor(g' / 2^20)` plus the carry of `g' mod 2^20 + low`, in `[0, 2048]` (`lut_index_faithful`). A DPF keyed at
//! `-mid mod 4096` with payload `1` turns that index into shares of `T[index]`: each evaluator computes
//! `sum_i v_i T[(i + floor(g_hat / 2^20)) mod 4096]` ([`eval_share`]).
//!
//! What this module does not do yet: authenticate anything. The 3-custodian gate also needs the mask's bits
//! dealt with MACs, bit-checked and range-checked (`low < 2^20`, `high < 2^29 - 2^22`), the DPF point bound to
//! `mid`'s bits (as `mask_bind` does for the ring mask), the one-hot check, and MACs on the output. `cost_model`
//! counts those words; they are the part of the gate that decides whether it beats the verified-truncation path on
//! bytes.

use crate::aes_ggm::{vdpf_eval_full_into, vdpf_gen, AesGgm, VdpfKey, VdpfScratch};
use crate::field61::{fp61_add, fp61_dot_rot, fp61_from_i64};

pub const LUT_SHIFT: u32 = 20;
pub const LUT_DOMAIN_BITS: usize = 12;
pub const LUT_DOMAIN: usize = 1 << LUT_DOMAIN_BITS;
/// Reachable indices: `floor(g' / 2^20) + carry in [0, 2048]`.
pub const LUT_ENTRIES: usize = (1 << (31 - LUT_SHIFT)) + 1;
pub const MASK_HIGH_BOUND: u64 = (1 << 29) - (1 << 22);
/// Shifted gate values are below this.
pub const G_BOUND: u64 = 1 << 31;

/// The mask in its three ranged parts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MaskParts {
    pub low: u64,
    pub mid: u64,
    pub high: u64,
}

impl MaskParts {
    /// Rejection-samples the parts from 64-bit words, so the mask is uniform on `[0, p - 1)`.
    pub fn sample(mut next: impl FnMut() -> u64) -> Self {
        loop {
            let (w0, w1) = (next(), next());
            let low = w0 & ((1 << 20) - 1);
            let mid = (w0 >> 20) & ((1 << 12) - 1);
            let high = w1 & ((1 << 29) - 1);
            if high < MASK_HIGH_BOUND {
                return Self { low, mid, high };
            }
        }
    }

    pub fn in_range(&self) -> bool {
        self.low < 1 << 20 && self.mid < 1 << 12 && self.high < MASK_HIGH_BOUND
    }

    /// `low + 2^20 mid + 2^32 high <= p - 2` for parts in range.
    pub fn value(&self) -> u64 {
        self.low + (self.mid << 20) + (self.high << 32)
    }
}

/// Public table: `entries[i]` is the `Fp61` encoding of the value at index `i` for `i < 2049`, zero above.
#[derive(Clone, Debug)]
pub struct WrapFreeTable {
    pub entries: Vec<u64>,
    pub bound: i64,
}

impl WrapFreeTable {
    /// From the 2,049 reachable values, each with `|v| <= bound`.
    pub fn from_values(vals: &[i64], bound: i64) -> Self {
        assert_eq!(vals.len(), LUT_ENTRIES);
        assert!(vals.iter().all(|v| v.abs() <= bound), "table value outside [-{bound}, {bound}]");
        let mut entries = vec![0u64; LUT_DOMAIN];
        for (e, &v) in entries.iter_mut().zip(vals) {
            *e = fp61_from_i64(v);
        }
        Self { entries, bound }
    }
}

/// `(floor(g_hat / 2^20) - mid) mod 4096`.
pub fn lut_index(g_hat: u64, mid: u64) -> usize {
    (((g_hat >> LUT_SHIFT) % LUT_DOMAIN as u64 + LUT_DOMAIN as u64 - mid) % LUT_DOMAIN as u64) as usize
}

/// The largest public scale `c` with `128 l1 2^c < 2^30`, for a column `L1` norm `l1` (`gate_shift_in_range`).
pub fn shift_for_l1(l1: u64) -> u32 {
    let b = 128 * l1.max(1);
    assert!(b < 1 << 30, "column L1 norm {l1} too large for the wrap-free gate");
    let mut c = 0;
    while b << (c + 1) < 1 << 30 {
        c += 1;
    }
    c
}

/// `g 2^c + 2^30`, refused unless it is in `[0, 2^31)`.
pub fn shift_gate(g: i64, c: u32) -> u64 {
    let v = (g << c) + (1 << 30);
    assert!((0..G_BOUND as i64).contains(&v), "gate value {g} at scale 2^{c} outside the wrap-free range");
    v as u64
}

/// The masked opening, or `None` when the evaluators must retry with a reserve mask (`g_hat < 2^31`). Refuses a gate
/// value outside `[0, 2^31)` or a mask outside its ranged parts: both void the index lemma.
pub fn open(g_prime: u64, mask: &MaskParts) -> Option<u64> {
    assert!(g_prime < G_BOUND, "shifted gate value {g_prime} >= 2^31");
    assert!(mask.in_range(), "mask parts out of range");
    let g_hat = fp61_add(g_prime, mask.value());
    (g_hat >= G_BOUND).then_some(g_hat)
}

/// Dealer: the DPF key pair at `-mid mod 4096` with payload `1`.
pub fn deal(g: &AesGgm, mask: &MaskParts, seed_a: [u8; 16], seed_b: [u8; 16]) -> (VdpfKey, VdpfKey) {
    let alpha = (LUT_DOMAIN - mask.mid as usize) % LUT_DOMAIN;
    vdpf_gen(g, LUT_DOMAIN_BITS, alpha, &[1], seed_a, seed_b)
}

/// Evaluator: `EvalFull`, then `sum_i v_i T[(i + floor(g_hat / 2^20)) mod 4096]`.
pub fn eval_share(g: &AesGgm, key: &VdpfKey, g_hat: u64, table: &WrapFreeTable, full: &mut Vec<u64>, sc: &mut VdpfScratch) -> u64 {
    full.resize(LUT_DOMAIN, 0);
    vdpf_eval_full_into(g, key, full, sc);
    fp61_dot_rot(full, &table.entries, ((g_hat >> LUT_SHIFT) % LUT_DOMAIN as u64) as usize)
}

/// Protocol-ideal words per gate (`Fp61` words, 8 bytes; MAC shares counted as one word each), given what an
/// authenticated bit costs in the layer it runs in.
#[derive(Clone, Copy, Debug)]
pub struct CostModel {
    /// Dealt bit: value correction plus MAC correction to one evaluator.
    pub words_per_dealt_bit: usize,
    /// Bit check `b (b - 1) = 0` (tuple and openings).
    pub words_per_bit_check: usize,
    /// One authenticated product (triple and openings), for the point binding and the high-range check.
    pub words_per_product: usize,
}

impl CostModel {
    /// `(offline words, online words)` per gate: 61 dealt and checked mask bits, 11 products for `omega^-mid`, 6 for
    /// "the top 7 bits of `high` are not all one", the DPF key's correction words to both evaluators
    /// (`key_bytes / 8` each), and online the masked opening (three words), the one-hot check (four) and the binding
    /// input (two).
    pub fn per_gate(&self, key_bytes: usize) -> (usize, usize) {
        let bits = 61;
        let offline = bits * (self.words_per_dealt_bit + self.words_per_bit_check) + 17 * self.words_per_product + 2 * key_bytes.div_ceil(8);
        let online = 3 + 4 + 2;
        (offline, online)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::field61::P61;

    struct Rng(u64);
    impl Rng {
        fn next(&mut self) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0
        }
    }

    fn table() -> (WrapFreeTable, Vec<i64>) {
        let vals: Vec<i64> = (0..LUT_ENTRIES as i64).map(|i| ((i * 37) % 1023) - 511).collect();
        (WrapFreeTable::from_values(&vals, 511), vals)
    }

    fn carry(gp: u64, low: u64) -> u64 {
        (((gp & ((1 << 20) - 1)) + low) >> 20) & 1
    }

    /// The two evaluators' shares sum to `T[floor(g' / 2^20) + carry]` at gate values across the whole range,
    /// including both ends, and every index is at most 2048.
    #[test]
    fn shares_sum_to_the_faithful_entry() {
        let g = AesGgm::new();
        let (t, vals) = table();
        let mut rng = Rng(0x1234_5678_9abc_def1);
        let (mut full, mut sc) = (Vec::new(), VdpfScratch::new());
        let mut gps: Vec<u64> = vec![0, 1, (1 << 20) - 1, 1 << 20, (1 << 30), G_BOUND - 1];
        gps.extend((0..200).map(|_| rng.next() % G_BOUND));
        let mut retries = 0;
        for (i, &gp) in gps.iter().enumerate() {
            let mask = MaskParts::sample(|| rng.next());
            assert!(mask.in_range() && mask.value() <= P61 - 2);
            let Some(g_hat) = open(gp, &mask) else {
                retries += 1;
                continue;
            };
            let idx = lut_index(g_hat, mask.mid);
            let want = (gp >> 20) + carry(gp, mask.low);
            assert_eq!(idx as u64, want);
            assert!(idx < LUT_ENTRIES);
            let (k_a, k_b) = deal(&g, &mask, [i as u8; 16], [!(i as u8); 16]);
            let y = fp61_add(eval_share(&g, &k_a, g_hat, &t, &mut full, &mut sc), eval_share(&g, &k_b, g_hat, &t, &mut full, &mut sc));
            assert_eq!(y, fp61_from_i64(vals[idx]));
        }
        assert_eq!(retries, 0, "a retry has probability 2^31 / p per gate");
    }

    /// A dealer whose DPF point is `-(mid + 1)` instead of `-mid` moves the output to the neighbouring entry: the
    /// arithmetic alone does not catch it, which is why the point must be bound to the mask's authenticated bits.
    #[test]
    fn dpf_point_off_by_one_reads_the_neighbouring_entry() {
        let g = AesGgm::new();
        let (t, vals) = table();
        let (mut full, mut sc) = (Vec::new(), VdpfScratch::new());
        let mask = MaskParts { low: 5, mid: 77, high: 1234 };
        let gp = 300 << 20;
        let g_hat = open(gp, &mask).unwrap();
        let bad = MaskParts { mid: mask.mid + 1, ..mask };
        let (k_a, k_b) = deal(&g, &bad, [1; 16], [2; 16]);
        let y = fp61_add(eval_share(&g, &k_a, g_hat, &t, &mut full, &mut sc), eval_share(&g, &k_b, g_hat, &t, &mut full, &mut sc));
        assert_eq!(y, fp61_from_i64(vals[299]));
        assert_ne!(y, fp61_from_i64(vals[300]));
    }

    /// A wrapped sum is refused for a retry. Since `p = 1 mod 2^32`, a wrap subtracts one from the low part, and the
    /// index goes wrong exactly when that borrows into `mid`: `g' = 2^20 + 1` with the largest mask `p - 2`
    /// (`low = 2^20 - 1`) wraps to `2^20 - 1`, whose index is `1`, while the faithful one is `1 + 1 = 2`.
    #[test]
    fn wrapped_opening_is_refused_for_retry() {
        let top = MaskParts { low: (1 << 20) - 1, mid: (1 << 12) - 1, high: MASK_HIGH_BOUND - 1 };
        assert_eq!(top.value(), P61 - 2);
        let gp = (1 << 20) + 1;
        assert_eq!(fp61_add(gp, top.value()), (1 << 20) - 1);
        assert_eq!(open(gp, &top), None);
        let faithful = (gp >> 20) + carry(gp, top.low);
        assert_eq!((faithful, lut_index((1 << 20) - 1, top.mid)), (2, 1), "skipping the retry would read a wrong entry");
        assert_eq!(open(G_BOUND - 1, &top), None);
        assert_eq!(open(5, &MaskParts { low: 0, mid: 0, high: 0 }), None);
        assert_eq!(open(G_BOUND - 1, &MaskParts { low: 0, mid: 0, high: 1 }), Some(G_BOUND - 1 + (1 << 32)));
    }

    /// Sampled masks are in range, at most `p - 2`, and spread over their parts: every 64th of the `mid` range and of
    /// the `high` range is hit in 20,000 draws, and the mean of `low` is within 2% of `2^19`.
    #[test]
    fn sampled_masks_are_in_range_and_spread() {
        let mut rng = Rng(77);
        let (mut mid_hit, mut high_hit, mut low_sum) = ([false; 64], [false; 64], 0f64);
        let n = 20_000;
        for _ in 0..n {
            let m = MaskParts::sample(|| rng.next());
            assert!(m.in_range());
            assert!(m.value() <= P61 - 2);
            mid_hit[(m.mid >> 6) as usize] = true;
            high_hit[(m.high * 64 / MASK_HIGH_BOUND) as usize] = true;
            low_sum += m.low as f64;
        }
        assert!(mid_hit.iter().all(|&h| h) && high_hit.iter().all(|&h| h));
        assert!((low_sum / n as f64 / (1u64 << 19) as f64 - 1.0).abs() < 0.02);
    }

    /// The public scale keeps the extreme gate values `+-128 l1` in `[0, 2^31)`, and one more doubling does not.
    #[test]
    fn shifted_gate_values_stay_below_2_31_and_one_more_doubling_does_not() {
        for l1 in [1u64, 127, 41_927, 5120 * 127, (1 << 23) - 1] {
            let c = shift_for_l1(l1);
            let g = 128 * l1 as i64;
            assert!(shift_gate(g, c) < G_BOUND && shift_gate(-g, c) < G_BOUND);
            assert!((g << (c + 1)) + (1 << 30) >= G_BOUND as i64);
        }
    }
}
