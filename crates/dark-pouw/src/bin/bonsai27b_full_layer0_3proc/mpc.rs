//! Three-custodian primitives over additive `Fp61` shares, run SPMD by each custodian process.
//!
//! Threat model: semi-honest, at most one corrupt custodian; one custodian per call acts as dealer `d` for
//! the other two (`a = d + 1`, `b = d + 2`). Correlations come from pairwise seeds (`d`-`a`, `d`-`b`) and the
//! dealer's private seed; the dealer sends only the corrections the receivers cannot expand themselves
//! (counted as offline traffic). Openings happen between `a` and `b` only, never towards `d`.
//! Outputs of every two-party primitive are shares held by `a` and `b` (`d` holds `0`).
//!
//! - [`Party::trunc_mod`]: shares mod `q` of `V in [0, (q-1)/2)` -> exact integer shares of
//!   `floor((V + half) / 2^s)` up to `-c, c in {0, 1}`, via the dealer pad `u = r_lo + bit (H + 1)` that makes
//!   `a`'s opening `z = V + u` uniform and the wrap `z >= H` a public bit (see `dark_nonlin::convert`), then a
//!   statistically masked (`2^-40`) re-share from `Z_{2^m}` to `Fp61`. Three rounds.
//! - [`Party::spline`]: the same conversion straight into the ring `Z_{2^R}` of a vector-payload `DPF` spline
//!   ([`dark_nonlin::vec_spline3pc`]), the masked opening of `hat`, local evaluation, and the one-hot check
//!   (two more rounds, batched per call). Three rounds to the output plus two for the check.
//! - [`Party::mul_map`] / [`Party::square`]: dealer-triple Beaver products after `d` hands its share to `a`.

use super::net::*;
use dark_nonlin::aes_ggm::{AesGgm, VdpfKey};
use dark_nonlin::field61::{fp61_add, fp61_mul, fp61_reduce128, fp61_sub, P61};
use dark_nonlin::vec_spline3pc::{
    blend_adjacent_leaf_slots, check_open_share, check_tuple_shares, check_z_share, cw_digest, vspline_deal, vspline_eval_share, CheckTupleShare, OneHotBatch,
    SketchShare, VecSplineScratch, VecSplineTable,
};
use dark_pouw::par::par_map;

pub const STAT_BITS: u32 = 40;

#[inline]
pub fn fp_from_i128(v: i128) -> u64 {
    let r = fp61_reduce128(v.unsigned_abs());
    if v < 0 { fp61_sub(0, r) } else { r }
}

#[inline]
pub fn fp_signed(v: u64) -> i128 {
    if v > P61 / 2 { v as i128 - P61 as i128 } else { v as i128 }
}

#[inline]
fn madd(a: u64, b: u64) -> u64 {
    fp61_add(a, b)
}

/// Spline call description: tables sharing one ring layout, input scale and per-element table index.
pub struct SplineSpec<'a> {
    pub tables: &'a [VecSplineTable],
    pub tab_of: Option<&'a [u16]>,
    /// The input is `v / 2^in_frac`; the table tick must be `2^-tick_frac` with `tick_frac <= in_frac`.
    pub in_frac: u32,
    /// `|v| < 2^val_bits`.
    pub val_bits: u32,
}

pub struct Party {
    pub id: usize,
    pub net: Mesh,
    pair: [[u8; 32]; 3],
    own: [u8; 32],
    call: u64,
    pub ggm: AesGgm,
    pub one_hot_gates: u64,
    pub spline_gates: u64,
    /// Malicious-dealer test: blend the first key of this custodian's first dealt spline call.
    pub tamper_onehot: bool,
}

impl Party {
    pub fn new(net: Mesh, pair: [[u8; 32]; 3], own: [u8; 32]) -> Self {
        Self { id: net.id, net, pair, own, call: 0, ggm: AesGgm::new(), one_hot_gates: 0, spline_gates: 0, tamper_onehot: false }
    }

    /// Next call index and its dealer (rotating unless forced).
    fn begin(&mut self, dealer: Option<usize>) -> (u64, usize, usize, usize) {
        let c = self.call;
        self.call += 1;
        let d = dealer.unwrap_or((c % 3) as usize);
        (c, d, (d + 1) % 3, (d + 2) % 3)
    }

    fn ps(&self, j: usize, label: &str, call: u64) -> Stream {
        assert_ne!(j, self.id);
        Stream::new(&self.pair[j], label, call)
    }

    /// A stream from this custodian's private seed (keys, noise seeds) outside the call sequence.
    pub fn own_stream(&self, label: &str) -> Stream {
        Stream::new(&self.own, label, u64::MAX)
    }

    fn os(&self, label: &str, call: u64) -> Stream {
        Stream::new(&self.own, label, call)
    }

    // --------------------------------------------------------------------------------------------------
    // Conversion core: shares mod q of V in [0, H_q) -> 2-of-2 shares mod 2^128 of V (held by a, b)
    // --------------------------------------------------------------------------------------------------

    /// Returns `(call, d, a, b, Some(shares mod 2^128 of V))` for `a`/`b`, `None` for `d`. `offset` is added by
    /// `a` to the reconstructed value before unwrapping.
    fn unwrap_core(&mut self, x: &[u64], q: u64, offset: u64, dealer: Option<usize>) -> (u64, usize, usize, usize, Option<Vec<u128>>) {
        let n = x.len();
        let (c, d, a, b) = self.begin(dealer);
        let hq = (q - 1) / 2;
        let me = self.id;
        if me == d {
            let mut own = self.os("unwrap/u", c);
            let mut sa = self.ps(a, "unwrap/a", c);
            let mut corr = Vec::with_capacity(40 * n);
            let mut zd = Vec::with_capacity(n);
            for i in 0..n {
                let u = own.below(q);
                let pad_d = own.below(q);
                let pad_a = sa.below(q);
                let (ra, ba) = (sa.u128(), sa.u128());
                let pad_b = ((u as u128 + 2 * q as u128 - pad_d as u128 - pad_a as u128) % q as u128) as u64;
                let bit = (u > hq) as u128;
                let r_lo = if u > hq { u - (hq + 1) } else { u } as u128;
                let rb = r_lo.wrapping_sub(ra);
                let bb = bit.wrapping_sub(ba);
                corr.extend_from_slice(&pad_b.to_le_bytes());
                corr.extend_from_slice(&rb.to_le_bytes());
                corr.extend_from_slice(&bb.to_le_bytes());
                zd.push(((x[i] as u128 + pad_d as u128) % q as u128) as u64);
            }
            self.net.exchange(vec![(b, corr)], &[], Traffic::Offline);
            self.net.exchange(vec![(a, enc_u64(&zd))], &[], Traffic::Online);
            (c, d, a, b, None)
        } else if me == a {
            let mut sd = self.ps(d, "unwrap/a", c);
            let r = self.net.exchange(Vec::new(), &[d, b], Traffic::Online);
            let (zd, zb) = (dec_u64(&r[0]), dec_u64(&r[1]));
            let mut kz = Vec::with_capacity(n);
            let mut out = Vec::with_capacity(n);
            for i in 0..n {
                let pad_a = sd.below(q);
                let (ra, ba) = (sd.u128(), sd.u128());
                let z = ((x[i] as u128 + pad_a as u128 + zd[i] as u128 + zb[i] as u128 + offset as u128) % q as u128) as u64;
                let wrap = z >= hq;
                let k: u128 = if wrap { (hq as u128 + 1).wrapping_neg() } else { hq as u128 };
                kz.push(wrap);
                out.push((z as u128).wrapping_sub(ra).wrapping_add(ba.wrapping_mul(k)));
            }
            self.net.exchange(vec![(b, enc_bits(&kz))], &[], Traffic::Online);
            (c, d, a, b, Some(out))
        } else {
            let corr = self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap();
            let mut zb = Vec::with_capacity(n);
            let mut rb = Vec::with_capacity(n);
            let mut bb = Vec::with_capacity(n);
            for i in 0..n {
                let o = 40 * i;
                let pad_b = u64::from_le_bytes(corr[o..o + 8].try_into().unwrap());
                rb.push(u128::from_le_bytes(corr[o + 8..o + 24].try_into().unwrap()));
                bb.push(u128::from_le_bytes(corr[o + 24..o + 40].try_into().unwrap()));
                zb.push(((x[i] as u128 + pad_b as u128) % q as u128) as u64);
            }
            self.net.exchange(vec![(a, enc_u64(&zb))], &[], Traffic::Online);
            let kz = dec_bits(&self.net.exchange(Vec::new(), &[a], Traffic::Online).pop().unwrap(), n);
            let out = (0..n)
                .map(|i| {
                    let k: u128 = if kz[i] { (hq as u128 + 1).wrapping_neg() } else { hq as u128 };
                    rb[i].wrapping_neg().wrapping_add(bb[i].wrapping_mul(k))
                })
                .collect();
            (c, d, a, b, Some(out))
        }
    }

    /// Shares mod `q` of `V = x + offset in [0, (q-1)/2)` -> `Fp61` shares of `floor((V + half)/2^shift) - sub_after`
    /// (error `-1` with small probability per entry), where `V >> shift < 2^out_bits`.
    #[allow(clippy::too_many_arguments)]
    pub fn trunc_mod(&mut self, x: &[u64], q: u64, offset: u64, shift: u32, round_half: bool, out_bits: u32, sub_after: u64, dealer: Option<usize>, out_mod: u64) -> Vec<u64> {
        let n = x.len();
        let (c, _d, a, b, sh) = self.unwrap_core(x, q, offset, dealer);
        let Some(sh) = sh else {
            return vec![0u64; n];
        };
        let half: u128 = if round_half && shift > 0 { 1u128 << (shift - 1) } else { 0 };
        let m = 128 - shift;
        let mmask: u128 = if m >= 128 { u128::MAX } else { (1u128 << m) - 1 };
        let mask_bits = out_bits + 1 + STAT_BITS;
        assert!(mask_bits + 2 <= m, "trunc ring too small");
        let me = self.id;
        if me == a {
            let tr: Vec<u128> = sh.iter().map(|&s| (s.wrapping_add(half) >> shift) & mmask).collect();
            let w = dec_u128(&self.net.exchange(Vec::new(), &[b], Traffic::Online).pop().unwrap());
            (0..n).map(|i| {
                let wv = tr[i].wrapping_add(w[i]) & mmask;
                if out_mod == P61 {
                    fp61_sub(fp61_reduce128(wv), fp61_reduce128(sub_after as u128))
                } else {
                    ((wv % out_mod as u128 + out_mod as u128 - (sub_after as u128 % out_mod as u128)) % out_mod as u128) as u64
                }
            }).collect()
        } else {
            let mut own = self.os("trunc/R", c);
            let rmask = (1u128 << mask_bits) - 1;
            let mut wv = Vec::with_capacity(n);
            let mut out = Vec::with_capacity(n);
            for &s in &sh {
                let r = own.u128() & rmask;
                wv.push(((s >> shift).wrapping_add(r)) & mmask);
                out.push(if out_mod == P61 { fp61_sub(0, fp61_reduce128(r)) } else { ((out_mod as u128 - r % out_mod as u128) % out_mod as u128) as u64 });
            }
            self.net.exchange(vec![(a, enc_u128(&wv))], &[], Traffic::Online);
            out
        }
    }

    /// Signed `|v| < 2^val_bits` (`Fp61`) -> `round(v / 2^shift)`.
    pub fn trunc(&mut self, x: &[u64], val_bits: u32, shift: u32) -> Vec<u64> {
        self.trunc_d(x, val_bits, shift, None)
    }

    pub fn trunc_d(&mut self, x: &[u64], val_bits: u32, shift: u32, dealer: Option<usize>) -> Vec<u64> {
        if shift == 0 {
            return x.to_vec();
        }
        assert!(val_bits <= 58 && shift <= val_bits);
        self.trunc_mod(x, P61, 1u64 << val_bits, shift, true, val_bits - shift + 1, 1u64 << (val_bits - shift), dealer, P61)
    }

    // --------------------------------------------------------------------------------------------------
    // Vector-payload DPF spline
    // --------------------------------------------------------------------------------------------------

    /// `Fp61` shares of `x = v / 2^in_frac` -> shares of `table(x)` at `2^table.out_bits` (held by `a`, `b`).
    pub fn spline(&mut self, spec: &SplineSpec, x: &[u64]) -> Vec<u64> {
        let n = x.len();
        let t0 = &spec.tables[0];
        for t in spec.tables {
            assert_eq!((t.k_bits, t.frac_bits, t.degree, t.x_min.to_bits(), t.width.to_bits()), (t0.k_bits, t0.frac_bits, t0.degree, t0.x_min.to_bits(), t0.width.to_bits()));
        }
        let rbits = t0.ring_bits() as u32;
        let rmask = t0.ring_mask() as u128;
        let tick_frac = (-(t0.tick().log2())).round() as i32;
        assert_eq!((2f64).powi(-tick_frac), t0.tick(), "table tick must be a power of two");
        assert!(tick_frac >= 0 && tick_frac as u32 <= spec.in_frac);
        let shift = spec.in_frac - tick_frac as u32;
        let xmin_ticks = (t0.x_min / t0.tick()).round() as i64;
        assert_eq!(xmin_ticks as f64 * t0.tick(), t0.x_min);
        let val = spec.val_bits;
        assert!(val <= 58 && shift <= val);
        // Ring value = round(v / 2^shift) - x_min_ticks; the unwrap adds 2^val first.
        let ring_off = (((-(1i128 << (val - shift)) - xmin_ticks as i128) % (1i128 << rbits)) + (1i128 << rbits)) as u128 & rmask;
        let half: u128 = if shift > 0 { 1u128 << (shift - 1) } else { 0 };
        let l = t0.payload_len();
        let rb = (rbits as usize).div_ceil(8);
        let kb_cw = VdpfKey::key_bytes(t0.k_bits, l) - 16;
        let tab = |i: usize| -> &VecSplineTable { &spec.tables[spec.tab_of.map(|v| v[i] as usize).unwrap_or(0)] };
        const CH: usize = 512;
        let chunks = n.div_ceil(CH);
        self.spline_gates += n as u64;

        let (c, d, a, b, sh) = self.unwrap_core(x, P61, 1u64 << val, None);
        let me = self.id;
        if me == d {
            // Keys, masks and check tuples, chunk-parallel from per-chunk streams.
            let pa = self.pair[a];
            let pb = self.pair[b];
            let own = self.own;
            let g = &self.ggm;
            let tamper = std::mem::replace(&mut self.tamper_onehot, false);
            let per: Vec<(Vec<u8>, Vec<u8>)> = par_map(chunks, |ch| {
                let mut sa = Stream::new(&pa, "spline/a", (c << 20) | ch as u64);
                let mut sb = Stream::new(&pb, "spline/b", (c << 20) | ch as u64);
                let mut so = Stream::new(&own, "spline/own", (c << 20) | ch as u64);
                let (mut to_a, mut to_b) = (Vec::new(), Vec::new());
                for i in ch * CH..((ch + 1) * CH).min(n) {
                    let (r_a, r_b) = (sa.u128() & rmask, sb.u128() & rmask);
                    let (seed_a, seed_b) = (sa.seed16(), sb.seed16());
                    let r_full = ((r_a + r_b) & rmask) as u32;
                    let (mut ka, _kb) = vspline_deal(g, tab(i), r_full, seed_a, seed_b);
                    if tamper && i == 0 {
                        // (1 - delta) e_alpha + delta e_{alpha+1}: unit sum unchanged.
                        let kk = tab(i).buckets();
                        let alpha = (kk - (r_full >> tab(i).frac_bits) as usize) & (kk - 1);
                        blend_adjacent_leaf_slots(&mut ka, alpha, 0x1234_5678);
                    }
                    let cw = ka.cw_bytes();
                    to_a.extend_from_slice(&cw);
                    to_b.extend_from_slice(&cw);
                    let (xx, yy) = (so.fp(), so.fp());
                    let ta = CheckTupleShare { x: sa.fp(), xx: sa.fp(), y: sa.fp(), xy: sa.fp() };
                    let full = check_tuple_shares(xx, yy, [ta.x, ta.xx, ta.y, ta.xy]);
                    for v in [full[1].x, full[1].xx, full[1].y, full[1].xy] {
                        to_b.extend_from_slice(&v.to_le_bytes());
                    }
                }
                (to_a, to_b)
            });
            let (mut to_a, mut to_b) = (Vec::new(), Vec::new());
            for (x_a, x_b) in per {
                to_a.extend_from_slice(&x_a);
                to_b.extend_from_slice(&x_b);
            }
            self.net.exchange(vec![(a, to_a), (b, to_b)], &[], Traffic::Offline);
            return vec![0u64; n];
        }
        let sh = sh.unwrap();
        let other = if me == a { b } else { a };
        let cws = self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap();
        let stride_b = kb_cw + 32;
        let my_stride = if me == a { kb_cw } else { stride_b };
        assert_eq!(cws.len(), n * my_stride);
        // Masks and roots from the pair stream with the dealer (same order as the dealer).
        let pd = self.pair[d];
        let lbl = if me == a { "spline/a" } else { "spline/b" };
        let per: Vec<Vec<(u128, [u8; 16], CheckTupleShare)>> = par_map(chunks, |ch| {
            let mut s = Stream::new(&pd, lbl, (c << 20) | ch as u64);
            (ch * CH..((ch + 1) * CH).min(n))
                .map(|i| {
                    let r = s.u128() & rmask;
                    let seed = s.seed16();
                    let t = if me == a {
                        CheckTupleShare { x: s.fp(), xx: s.fp(), y: s.fp(), xy: s.fp() }
                    } else {
                        let o = i * my_stride + kb_cw;
                        let v: Vec<u64> = (0..4).map(|k| u64::from_le_bytes(cws[o + 8 * k..o + 8 * k + 8].try_into().unwrap())).collect();
                        CheckTupleShare { x: v[0], xx: v[1], y: v[2], xy: v[3] }
                    };
                    (r, seed, t)
                })
                .collect()
        });
        let corr: Vec<(u128, [u8; 16], CheckTupleShare)> = per.into_iter().flatten().collect();
        // Masked ring opening.
        let my_ring: Vec<u64> = (0..n)
            .map(|i| {
                let base = if me == a { sh[i].wrapping_add(half) >> shift } else { sh[i] >> shift };
                let base = if me == a { base.wrapping_add(ring_off) } else { base };
                ((base.wrapping_add(corr[i].0)) & rmask) as u64
            })
            .collect();
        let other_ring = dec_w(&self.net.exchange(vec![(other, enc_w(&my_ring, rb))], &[other], Traffic::Online).pop().unwrap(), rb);
        let hats: Vec<u32> = (0..n).map(|i| ((my_ring[i] as u128 + other_ring[i] as u128) & rmask) as u32).collect();
        // One-hot batch challenge from the pair seed and every correction word of this call.
        let digest = cw_digest((0..n).map(|i| &cws[i * my_stride..i * my_stride + kb_cw]));
        let batch = OneHotBatch::derive(&self.pair[other][..16].try_into().unwrap(), c, &digest, t0.buckets());
        let party_bit = if me == a { 0u8 } else { 1u8 };
        let g = &self.ggm;
        let res: Vec<Vec<(u64, u64, u64, SketchShare)>> = par_map(chunks, |ch| {
            let mut sc = VecSplineScratch::new();
            (ch * CH..((ch + 1) * CH).min(n))
                .map(|i| {
                    let key = VdpfKey::from_cw_bytes(t0.k_bits, l, party_bit, corr[i].1, &cws[i * my_stride..i * my_stride + kb_cw]).expect("cw");
                    let mut key = key;
                    key.root_seed[0] &= 0xfe;
                    let gc = batch.gate(i as u64, l);
                    let (y, sk) = vspline_eval_share(g, tab(i), &key, hats[i], Some((&batch, &gc)), &mut sc);
                    let (e, dd) = check_open_share(&sk, &corr[i].2);
                    (y, e, dd, sk)
                })
                .collect()
        });
        let res: Vec<(u64, u64, u64, SketchShare)> = res.into_iter().flatten().collect();
        // Check round 1: open e, d; round 2: the batched residual.
        let mut ed = Vec::with_capacity(2 * n);
        for r in &res {
            ed.push(r.1);
            ed.push(r.2);
        }
        let their = dec_u64(&self.net.exchange(vec![(other, enc_u64(&ed))], &[other], Traffic::Online).pop().unwrap());
        let zs: Vec<u64> = par_map(chunks, |ch| {
            let mut acc = 0u64;
            for i in ch * CH..((ch + 1) * CH).min(n) {
                let sk = &res[i].3;
                let gc = batch.gate(i as u64, l);
                let e = fp61_add(ed[2 * i], their[2 * i]);
                let dd = fp61_add(ed[2 * i + 1], their[2 * i + 1]);
                acc = fp61_add(acc, check_z_share(me == a, sk, &corr[i].2, e, dd, &gc));
            }
            acc
        });
        let z_me = zs.into_iter().fold(0, fp61_add);
        let z_other = dec_u64(&self.net.exchange(vec![(other, enc_u64(&[z_me]))], &[other], Traffic::Online).pop().unwrap())[0];
        assert_eq!(fp61_add(z_me, z_other), 0, "custodian {me}: one-hot check rejected the dealer's keys (call {c})");
        self.one_hot_gates += n as u64;
        res.into_iter().map(|r| r.0).collect()
    }

    /// Spline, then truncate its `Q_out` output to `2^out_frac` (`|f| < 2^out_int_bits`).
    pub fn spline_to(&mut self, spec: &SplineSpec, x: &[u64], out_frac: u32, out_int_bits: u32) -> Vec<u64> {
        let y = self.spline(spec, x);
        let ob = spec.tables[0].out_bits;
        self.trunc(&y, ob + out_int_bits, ob - out_frac)
    }

    // --------------------------------------------------------------------------------------------------
    // Beaver products
    // --------------------------------------------------------------------------------------------------

    /// `z_i = x_i * y_{map(i)}` (no truncation; output scale is the sum of the input scales).
    pub fn mul_map(&mut self, x: &[u64], y: &[u64], map: &[u32]) -> Vec<u64> {
        let (n, m) = (x.len(), y.len());
        assert_eq!(map.len(), n);
        let (c, d, a, b) = self.begin(None);
        let me = self.id;
        if me == d {
            let mut sa = self.ps(a, "mul/a", c);
            let mut sb = self.ps(b, "mul/b", c);
            let (aa, ba): (Vec<u64>, Vec<u64>) = ((0..n).map(|_| sa.fp()).collect(), (0..m).map(|_| sa.fp()).collect());
            let ga: Vec<u64> = (0..n).map(|_| sa.fp()).collect();
            let (ab, bbv): (Vec<u64>, Vec<u64>) = ((0..n).map(|_| sb.fp()).collect(), (0..m).map(|_| sb.fp()).collect());
            let gb: Vec<u64> = (0..n)
                .map(|i| {
                    let j = map[i] as usize;
                    fp61_sub(fp61_mul(fp61_add(aa[i], ab[i]), fp61_add(ba[j], bbv[j])), ga[i])
                })
                .collect();
            self.net.exchange(vec![(b, enc_u64(&gb))], &[], Traffic::Offline);
            let mut msg = enc_u64(x);
            msg.extend_from_slice(&enc_u64(y));
            self.net.exchange(vec![(a, msg)], &[], Traffic::Online);
            return vec![0u64; n];
        }
        let other = if me == a { b } else { a };
        let mut s = self.ps(d, if me == a { "mul/a" } else { "mul/b" }, c);
        let (al, be): (Vec<u64>, Vec<u64>) = ((0..n).map(|_| s.fp()).collect(), (0..m).map(|_| s.fp()).collect());
        let (mut xs, mut ys) = (x.to_vec(), y.to_vec());
        let ga: Vec<u64> = if me == a {
            let ga = (0..n).map(|_| s.fp()).collect();
            let r = self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap();
            let v = dec_u64(&r);
            for i in 0..n {
                xs[i] = madd(xs[i], v[i]);
            }
            for j in 0..m {
                ys[j] = madd(ys[j], v[n + j]);
            }
            ga
        } else {
            dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap())
        };
        let mut ef: Vec<u64> = (0..n).map(|i| fp61_sub(xs[i], al[i])).collect();
        ef.extend((0..m).map(|j| fp61_sub(ys[j], be[j])));
        let th = dec_u64(&self.net.exchange(vec![(other, enc_u64(&ef))], &[other], Traffic::Online).pop().unwrap());
        let e: Vec<u64> = (0..n).map(|i| fp61_add(ef[i], th[i])).collect();
        let f: Vec<u64> = (0..m).map(|j| fp61_add(ef[n + j], th[n + j])).collect();
        (0..n)
            .map(|i| {
                let j = map[i] as usize;
                let mut z = fp61_add(ga[i], fp61_add(fp61_mul(e[i], be[j]), fp61_mul(f[j], al[i])));
                if me == a {
                    z = fp61_add(z, fp61_mul(e[i], f[j]));
                }
                z
            })
            .collect()
    }

    pub fn mul(&mut self, x: &[u64], y: &[u64]) -> Vec<u64> {
        let map: Vec<u32> = (0..x.len() as u32).collect();
        self.mul_map(x, y, &map)
    }

    /// `x_i * y_{i / group}` (row broadcast).
    pub fn mul_rows(&mut self, x: &[u64], y: &[u64], group: usize) -> Vec<u64> {
        let map: Vec<u32> = (0..x.len()).map(|i| (i / group) as u32).collect();
        self.mul_map(x, y, &map)
    }

    /// `x_i^2` from a dealer square tuple `(alpha, alpha^2)`.
    pub fn square(&mut self, x: &[u64]) -> Vec<u64> {
        let n = x.len();
        let (c, d, a, b) = self.begin(None);
        let me = self.id;
        if me == d {
            let mut sa = self.ps(a, "sq/a", c);
            let mut sb = self.ps(b, "sq/b", c);
            let aa: Vec<u64> = (0..n).map(|_| sa.fp()).collect();
            let qa: Vec<u64> = (0..n).map(|_| sa.fp()).collect();
            let ab: Vec<u64> = (0..n).map(|_| sb.fp()).collect();
            let qb: Vec<u64> = (0..n).map(|i| { let al = fp61_add(aa[i], ab[i]); fp61_sub(fp61_mul(al, al), qa[i]) }).collect();
            self.net.exchange(vec![(b, enc_u64(&qb))], &[], Traffic::Offline);
            self.net.exchange(vec![(a, enc_u64(x))], &[], Traffic::Online);
            return vec![0u64; n];
        }
        let other = if me == a { b } else { a };
        let mut s = self.ps(d, if me == a { "sq/a" } else { "sq/b" }, c);
        let al: Vec<u64> = (0..n).map(|_| s.fp()).collect();
        let mut xs = x.to_vec();
        let qs: Vec<u64> = if me == a {
            let q = (0..n).map(|_| s.fp()).collect();
            let v = dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap());
            for i in 0..n {
                xs[i] = madd(xs[i], v[i]);
            }
            q
        } else {
            dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap())
        };
        let em: Vec<u64> = (0..n).map(|i| fp61_sub(xs[i], al[i])).collect();
        let th = dec_u64(&self.net.exchange(vec![(other, enc_u64(&em))], &[other], Traffic::Online).pop().unwrap());
        (0..n)
            .map(|i| {
                let e = fp61_add(em[i], th[i]);
                let mut z = fp61_add(qs[i], fp61_mul(fp61_add(e, e), al[i]));
                if me == a {
                    z = fp61_add(z, fp61_mul(e, e));
                }
                z
            })
            .collect()
    }

    /// Hand `d`'s share to `a` so the pair holds 2-of-2 shares (one online message `d -> a`).
    pub fn to_pair(&mut self, x: &[u64], d: usize) -> Vec<u64> {
        let (a, _b) = ((d + 1) % 3, (d + 2) % 3);
        let me = self.id;
        if me == d {
            self.net.exchange(vec![(a, enc_u64(x))], &[], Traffic::Online);
            vec![0u64; x.len()]
        } else if me == a {
            let v = dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Online).pop().unwrap());
            x.iter().zip(v).map(|(&p, q)| fp61_add(p, q)).collect()
        } else {
            x.to_vec()
        }
    }

    /// Batched matrix Beaver products `X_h (m x k) * Y_h (k x n)` with a fixed dealer `d`; inputs must already
    /// be 2-of-2 between `a = d+1`, `b = d+2` (`d` passes zeros). `gram` reuses `X`'s mask for `Y = X^T`
    /// (`Y` ignored).
    pub fn matmul_pair(&mut self, d: usize, xs: &[Vec<u64>], ys: &[Vec<u64>], m: usize, k: usize, n: usize, gram: bool) -> Vec<Vec<u64>> {
        let h = xs.len();
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let c = self.call;
        self.call += 1;
        let me = self.id;
        let gen = |s: &mut Stream| -> (Vec<Vec<u64>>, Vec<Vec<u64>>) {
            let am: Vec<Vec<u64>> = (0..h).map(|_| s.fps(m * k)).collect();
            let bm: Vec<Vec<u64>> = if gram { Vec::new() } else { (0..h).map(|_| s.fps(k * n)).collect() };
            (am, bm)
        };
        let matmul = |x: &[u64], y: &[u64], ytrans: bool| -> Vec<u64> {
            let mut out = vec![0u64; m * n];
            for i in 0..m {
                for j in 0..n {
                    let mut acc = 0u128;
                    let mut res = 0u64;
                    for t in 0..k {
                        let yv = if ytrans { y[j * k + t] } else { y[t * n + j] };
                        acc += x[i * k + t] as u128 * yv as u128;
                        if t % 32 == 31 {
                            res = fp61_add(res, fp61_reduce128(acc));
                            acc = 0;
                        }
                    }
                    out[i * n + j] = fp61_add(res, fp61_reduce128(acc));
                }
            }
            out
        };
        if me == d {
            let mut sa = self.ps(a, "mm/a", c);
            let mut sb = self.ps(b, "mm/b", c);
            let (aa, ba) = gen(&mut sa);
            let ca: Vec<Vec<u64>> = (0..h).map(|_| sa.fps(m * n)).collect();
            let (ab, bb) = gen(&mut sb);
            let mut corr = Vec::new();
            for hh in 0..h {
                let am: Vec<u64> = (0..m * k).map(|i| fp61_add(aa[hh][i], ab[hh][i])).collect();
                let cfull = if gram {
                    matmul(&am, &am, true)
                } else {
                    let bm: Vec<u64> = (0..k * n).map(|i| fp61_add(ba[hh][i], bb[hh][i])).collect();
                    matmul(&am, &bm, false)
                };
                let cb: Vec<u64> = (0..m * n).map(|i| fp61_sub(cfull[i], ca[hh][i])).collect();
                corr.extend_from_slice(&enc_u64(&cb));
            }
            self.net.exchange(vec![(b, corr)], &[], Traffic::Offline);
            return (0..h).map(|_| vec![0u64; m * n]).collect();
        }
        let other = if me == a { b } else { a };
        let mut s = self.ps(d, if me == a { "mm/a" } else { "mm/b" }, c);
        let (am, bm) = gen(&mut s);
        let cm: Vec<Vec<u64>> = if me == a {
            (0..h).map(|_| s.fps(m * n)).collect()
        } else {
            let v = dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap());
            (0..h).map(|hh| v[hh * m * n..(hh + 1) * m * n].to_vec()).collect()
        };
        let mut msg = Vec::new();
        for hh in 0..h {
            msg.extend((0..m * k).map(|i| fp61_sub(xs[hh][i], am[hh][i])));
            if !gram {
                msg.extend((0..k * n).map(|i| fp61_sub(ys[hh][i], bm[hh][i])));
            }
        }
        let th = dec_u64(&self.net.exchange(vec![(other, enc_u64(&msg))], &[other], Traffic::Online).pop().unwrap());
        let per = if gram { m * k } else { m * k + k * n };
        let outs: Vec<Vec<u64>> = par_map(h, |hh| {
            let o = hh * per;
            let e: Vec<u64> = (0..m * k).map(|i| fp61_add(msg[o + i], th[o + i])).collect();
            let (f, ytrans, bmat): (Vec<u64>, bool, &Vec<u64>) = if gram {
                (e.clone(), true, &am[hh])
            } else {
                ((0..k * n).map(|i| fp61_add(msg[o + m * k + i], th[o + m * k + i])).collect(), false, &bm[hh])
            };
            // z = [a] E F + E B_p + A_p F + C_p
            let eb = matmul(&e, bmat, ytrans);
            let af = matmul(&am[hh], &f, ytrans);
            let mut z: Vec<u64> = (0..m * n).map(|i| fp61_add(fp61_add(eb[i], af[i]), cm[hh][i])).collect();
            if me == a {
                let ef = matmul(&e, &f, ytrans);
                for i in 0..m * n {
                    z[i] = fp61_add(z[i], ef[i]);
                }
            }
            z
        });
        outs
    }

    /// Gated-delta-rule core in chunked form with dealer `d` fixed (inputs 2-of-2 between `a`, `b`):
    /// `delta_t = bv_t - sum_{s<t} L_ts delta_s` (forward substitution), then `core_t = sum_{s<=t} P_ts delta_s`.
    /// `l`/`p` are per-head `t x t` matrices (row-major, `L` strictly lower at `2^fl`, `P` lower at `2^fp`), `bv` per-head
    /// `t x hd` at `2^fd`. One matrix-Beaver mask `B` on `Delta` serves both products: `F_s = delta_s - B_s` is opened
    /// once, right after `delta_s` exists, and `E = L - A`, `E' = P - A'` once at the start.
    #[allow(clippy::too_many_arguments)]
    pub fn gdn_forward_sub(&mut self, d: usize, l: &[Vec<u64>], p: &[Vec<u64>], bv: &[Vec<u64>], t: usize, hd: usize, fl: u32, fp: u32, fd: u32, core_frac: u32, delta_int_bits: u32, core_int_bits: u32) -> Vec<Vec<u64>> {
        let h = l.len();
        let (a, b) = ((d + 1) % 3, (d + 2) % 3);
        let c = self.call;
        self.call += 1;
        let me = self.id;
        let tt = t * t;
        let gen = |s: &mut Stream| -> (Vec<Vec<u64>>, Vec<Vec<u64>>, Vec<Vec<u64>>) {
            let am = (0..h).map(|_| s.fps(tt)).collect();
            let ap = (0..h).map(|_| s.fps(tt)).collect();
            let bm = (0..h).map(|_| s.fps(t * hd)).collect();
            (am, ap, bm)
        };
        // C_t = sum_{s<t} A_ts B_s ; C'_t = sum_{s<=t} A'_ts B_s
        let cprod = |am: &[u64], bm: &[u64], incl: bool| -> Vec<u64> {
            let mut out = vec![0u64; t * hd];
            for ti in 0..t {
                let lim = if incl { ti + 1 } else { ti };
                for si in 0..lim {
                    let av = am[ti * t + si];
                    for j in 0..hd {
                        out[ti * hd + j] = fp61_add(out[ti * hd + j], fp61_mul(av, bm[si * hd + j]));
                    }
                }
            }
            out
        };
        if me == d {
            let mut sa = self.ps(a, "fs/a", c);
            let mut sb = self.ps(b, "fs/b", c);
            let (aa, apa, ba) = gen(&mut sa);
            let (ca, cpa): (Vec<Vec<u64>>, Vec<Vec<u64>>) = ((0..h).map(|_| sa.fps(t * hd)).collect(), (0..h).map(|_| sa.fps(t * hd)).collect());
            let (ab, apb, bb) = gen(&mut sb);
            let mut corr = Vec::new();
            for hh in 0..h {
                let am: Vec<u64> = (0..tt).map(|i| fp61_add(aa[hh][i], ab[hh][i])).collect();
                let ap: Vec<u64> = (0..tt).map(|i| fp61_add(apa[hh][i], apb[hh][i])).collect();
                let bm: Vec<u64> = (0..t * hd).map(|i| fp61_add(ba[hh][i], bb[hh][i])).collect();
                let cf = cprod(&am, &bm, false);
                let cpf = cprod(&ap, &bm, true);
                corr.extend(enc_u64(&(0..t * hd).map(|i| fp61_sub(cf[i], ca[hh][i])).collect::<Vec<_>>()));
                corr.extend(enc_u64(&(0..t * hd).map(|i| fp61_sub(cpf[i], cpa[hh][i])).collect::<Vec<_>>()));
            }
            self.net.exchange(vec![(b, corr)], &[], Traffic::Offline);
            for _ in 0..t {
                self.trunc_d(&vec![0u64; h * hd], fl + fd + delta_int_bits, fl, Some(d));
            }
            let z = vec![0u64; h * t * hd];
            let out = self.trunc_d(&z, fp + fd + core_int_bits, fp + fd - core_frac, Some(d));
            return (0..h).map(|hh| out[hh * t * hd..(hh + 1) * t * hd].to_vec()).collect();
        }
        let other = if me == a { b } else { a };
        let lead = me == a;
        let mut s = self.ps(d, if lead { "fs/a" } else { "fs/b" }, c);
        let (am, ap, bm) = gen(&mut s);
        let (cm, cpm): (Vec<Vec<u64>>, Vec<Vec<u64>>) = if lead {
            ((0..h).map(|_| s.fps(t * hd)).collect(), (0..h).map(|_| s.fps(t * hd)).collect())
        } else {
            let v = dec_u64(&self.net.exchange(Vec::new(), &[d], Traffic::Offline).pop().unwrap());
            let blk = t * hd;
            ((0..h).map(|hh| v[2 * hh * blk..(2 * hh + 1) * blk].to_vec()).collect(), (0..h).map(|hh| v[(2 * hh + 1) * blk..(2 * hh + 2) * blk].to_vec()).collect())
        };
        // Open E = L - A (s < t) and E' = P - A' (s <= t).
        let mut msg = Vec::with_capacity(2 * h * tt);
        for hh in 0..h {
            msg.extend((0..tt).map(|i| fp61_sub(l[hh][i], am[hh][i])));
            msg.extend((0..tt).map(|i| fp61_sub(p[hh][i], ap[hh][i])));
        }
        let th = dec_u64(&self.net.exchange(vec![(other, enc_u64(&msg))], &[other], Traffic::Online).pop().unwrap());
        let e: Vec<Vec<u64>> = (0..h).map(|hh| (0..tt).map(|i| fp61_add(msg[2 * hh * tt + i], th[2 * hh * tt + i])).collect()).collect();
        let ep: Vec<Vec<u64>> = (0..h).map(|hh| (0..tt).map(|i| fp61_add(msg[(2 * hh + 1) * tt + i], th[(2 * hh + 1) * tt + i])).collect()).collect();
        let mut f: Vec<Vec<u64>> = (0..h).map(|_| vec![0u64; t * hd]).collect();
        let mut delta: Vec<Vec<u64>> = (0..h).map(|_| vec![0u64; t * hd]).collect();
        let up = 1u64 << fl;
        for ti in 0..t {
            let pre: Vec<u64> = (0..h * hd)
                .map(|ij| {
                    let (hh, j) = (ij / hd, ij % hd);
                    let mut acc = cm[hh][ti * hd + j];
                    for si in 0..ti {
                        let (ev, av, fv, bv_) = (e[hh][ti * t + si], am[hh][ti * t + si], f[hh][si * hd + j], bm[hh][si * hd + j]);
                        acc = fp61_add(acc, fp61_add(fp61_mul(ev, bv_), fp61_mul(av, fv)));
                        if lead {
                            acc = fp61_add(acc, fp61_mul(ev, fv));
                        }
                    }
                    fp61_sub(fp61_mul(bv[hh][ti * hd + j], up), acc)
                })
                .collect();
            let dt = self.trunc_d(&pre, fl + fd + delta_int_bits, fl, Some(d));
            let mine: Vec<u64> = (0..h * hd).map(|ij| fp61_sub(dt[ij], bm[ij / hd][ti * hd + ij % hd])).collect();
            let th = dec_u64(&self.net.exchange(vec![(other, enc_u64(&mine))], &[other], Traffic::Online).pop().unwrap());
            for ij in 0..h * hd {
                let (hh, j) = (ij / hd, ij % hd);
                f[hh][ti * hd + j] = fp61_add(mine[ij], th[ij]);
                delta[hh][ti * hd + j] = dt[ij];
            }
        }
        let pre: Vec<u64> = (0..h * t * hd)
            .map(|idx| {
                let (hh, r) = (idx / (t * hd), idx % (t * hd));
                let (ti, j) = (r / hd, r % hd);
                let mut acc = cpm[hh][r];
                for si in 0..=ti {
                    let (ev, av, fv, bv_) = (ep[hh][ti * t + si], ap[hh][ti * t + si], f[hh][si * hd + j], bm[hh][si * hd + j]);
                    acc = fp61_add(acc, fp61_add(fp61_mul(ev, bv_), fp61_mul(av, fv)));
                    if lead {
                        acc = fp61_add(acc, fp61_mul(ev, fv));
                    }
                }
                acc
            })
            .collect();
        let _ = &delta;
        let out = self.trunc_d(&pre, fp + fd + core_int_bits, fp + fd - core_frac, Some(d));
        (0..h).map(|hh| out[hh * t * hd..(hh + 1) * t * hd].to_vec()).collect()
    }

    /// Send my share to the client.
    pub fn open_to_client(&mut self, tag: &str, frac: u32, x: &[u64]) {
        let mut msg = Vec::with_capacity(16 + tag.len() + 8 * x.len());
        msg.extend_from_slice(&(tag.len() as u32).to_le_bytes());
        msg.extend_from_slice(tag.as_bytes());
        msg.extend_from_slice(&frac.to_le_bytes());
        msg.extend_from_slice(&enc_u64(x));
        self.net.client.send(&msg).expect("client send");
    }
}
