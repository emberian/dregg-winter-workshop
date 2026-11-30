// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Tier-1 Open-Weight Confidential LLM Prefill (`ct x pub W`):
//! **6-Plane Structured `C_127^(7)[Y]/(Y^128+1)` RNS Subring RLWE** (`N_ring = 2,304`, `gcd(256, 127) = 1`)
//! over exact 6-prime RNS modulus `Q_PT6 = 251 * 241 * 239 * 233 * 229 * 227 = 175,107,974,924,611` (`47.32b`).
//!
//! - Public weights `W in [-127, 127]^{K x N}` (`INT8`): `0 B` upload!
//! - Private activations `X in [-127, 127]^{B_tok x K}` (`INT8`): `32 B` PRG seed `seed_a` + `B_tok x K` (6 B/entry)!
//! - Exact RNS isomorphism `Z_{Q_PT6} ~= prod_{t=0}^5 GF(p_t)`: **only 6 prime INT8 planes** (`3.0x` fewer than 18)!
//! - At `Delta = 2^20`, `K = 4096` `INT8 x INT8`: worst-case `|E*W| <= 520,192 < 524,288 = Delta/2` (**0 worst-case failures**!),
//!   and client decryption runs in `O(N_ring log N_ring)` via exact integer lift through `P61` slot x NTT (`< 0.1%` of GEMM)!
//! - The single-key bound above assumes `|e| <= 1`. The 3-custodian path sums three noise draws (`|e| <= 3`) and
//!   rounds inside `[-Delta/4, Delta/4)`; its correctness is statistical, enforced per call by `dec_noise_tail_log2`.
//! - Every encryption draws `seed_a` and its noise seeds from a `SeedSource` and takes a fresh per-key batch index.

use crate::barrett::Barrett;
use crate::field::Prime;
use crate::par::{par_chunks_mut, par_map};
use crate::proof_freivalds::{signed_operand_digest, weight_digest_i8, Settled, SettledRelation, SettlementMismatch};
use crate::compact_mlwe::SampleCapExceeded;
use crate::xof::{ds, BatchCounter, Digest, FieldStream, SeedSource, Ts};
use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use hfhss_benches::{add_p61, mul_p61, reduce_p61_u128, sub_p61, NegacyclicNtt, C127_DEG, P61};

pub const PRIMES6_PT: [u32; 6] = [251, 241, 239, 233, 229, 227];
pub const Q_PT6: u64 = 251 * 241 * 239 * 233 * 229 * 227; // 175,107,974,924,611 (~2^47.315)
pub const NY_PT: usize = 128;
/// `2,304`; `gcd(256, 127) = 1` (zero splitting). At `Q_PT6`, one corrupt custodian faces two honest uniform
/// ternary shares and two honest per-party noises: `validation/concrete_lattice_estimator.py` puts the best
/// lattice attack (ordered dual hybrid) at `2^134.3` classical, [`PT6_ONE_CORRUPT_MIN_BITS`] the floor its test
/// holds it to. With the earlier sparse shares (`P(+-1) = 1/9`) and noises (`P(+-1) = 1/8`) it was `2^128.1`.
pub const RING_N_PT: usize = C127_DEG * NY_PT;
/// Floor on the one-corrupt row's classical estimate: 128 bits plus the 2.6 bits by which reduced-dimension
/// primal runs on these samplers beat the estimator's prediction (`notes/cryptanalysis-sample-caps-and-reduced-attacks.md`),
/// rounded up to 4.
pub const PT6_ONE_CORRUPT_MIN_BITS: f64 = 132.0;

/// One coefficient of a custodian's key share, and one per-party noise draw of the 3-custodian encryption:
/// uniform on `{-1, 0, 1}`. Only `|v| <= 1` enters correctness (`RING_PRODUCT_BOUND`, `DEC_3C_NOISE_ABS_MAX`),
/// so the density is free; a sparser draw only lowers the entropy the one- and two-corrupt views face.
fn pt6_ternary(st: &mut FieldStream) -> i8 {
    st.next_mod(3) as i8 - 1
}
/// Ciphertext entries (`b_tok * k` per encryption) a key may produce. Each entry is an LWE sample in
/// `RING_N_PT` unknowns, so with known plaintext (activations of a public prompt prefix under public weights)
/// Arora-Ge linearisation needs `C(2304 + D, D)` of them, `D` the size of the noise support the attacker faces.
/// The encryption that would cross a cap is refused before any seed or batch is drawn.
///
/// [`SeededPt6ActCt::encrypt`] (one key, noise in `{-1, 0, 1}`, `D = 3`): linearisation at `2^30.9`; at
/// `2^24` entries XL needs degree 11 and `2^97.7` monomials (`2^231` at `omega = 2.37`, `2^195` at 2).
pub const PT6_SINGLE_KEY_ROW_CAP: u64 = 1 << 24;
/// [`SeededPt6ActCt::encrypt_3custodian_shares_with`] against one corrupt custodian (two honest per-party
/// noises, `D = 5`): linearisation at `2^49`; at `2^40` entries XL needs degree 12 and `2^105` monomials
/// (`2^249` at `omega = 2.37`, `2^210` at 2). `validation/concrete_lattice_estimator.py` charges both rows.
/// Not covered: two colluding custodians face one honest share and its `D = 3` noise, so linearisation needs
/// only `C(2307, 3) = 2^30.9` entries (`2^73.3`), far inside this cap.
pub const PT6_JOINT_KEY_ROW_CAP: u64 = 1 << 40;

/// The row counter of one secret, shared by every key object holding it. Keygen is a pure function of its
/// seed, so a key re-derived from the same seed (a restart, a second `keygen_pt6_share` call) holds the same
/// secret; keying the counter on a digest of the secret, not on the object, keeps the cap per secret within
/// the process. A count that must survive the process has to be stored with the seed; that is not done here.
fn row_ledger(label: &[u8], parts: &[&[u64]]) -> Arc<AtomicU64> {
    static LEDGER: OnceLock<Mutex<HashMap<(Vec<u8>, Digest), Arc<AtomicU64>>>> = OnceLock::new();
    let mut h = Ts::new(ds::KEYGEN);
    h.absorb(b"pt6-row-ledger").absorb(label);
    for part in parts {
        h.absorb_u64(part.len() as u64);
        for &v in *part {
            h.absorb_u64(v);
        }
    }
    let id = h.digest();
    let mut ledger = LEDGER.get_or_init(Default::default).lock().expect("row ledger poisoned");
    ledger.entry((label.to_vec(), id)).or_insert_with(|| Arc::new(AtomicU64::new(0))).clone()
}

fn charge_rows(used: &AtomicU64, requested: u64, cap: u64) -> Result<(), SampleCapExceeded> {
    used.fetch_update(Ordering::SeqCst, Ordering::SeqCst, |u| u.checked_add(requested).filter(|&t| t <= cap))
        .map(|_| ())
        .map_err(|rows_used| SampleCapExceeded { requested_rows: requested, rows_used, cap })
}

pub const DELTA_PT6: u64 = 1u64 << 20;         // 1,048,576: 0 worst-case INT8xINT8 failures at K <= 4096!
/// Division-free reduction modulo `Q_PT6` for `|x| < 2^96`.
const BQPT6: Barrett = Barrett::new(Q_PT6);
/// `|(s * x)_Z| <= 128 * 18 * 2 * (Q_PT6 / 2)` for every ring product formed by [`SubringPt6Ctx::mul_mod_qpt6`].
const RING_PRODUCT_BOUND: u64 = 128 * 18 * 2 * (Q_PT6 / 2);
const _: () = assert!(RING_PRODUCT_BOUND < P61 / 2);

/// Residue mod `P61` of `v in [0, Q_PT6)` read as its centered representative (`v - Q_PT6` above `Q_PT6 / 2`).
#[inline(always)]
fn centered_qpt6_mod_p61(v: u64) -> u64 {
    v + (P61 - Q_PT6) * ((v > Q_PT6 / 2) as u64)
}

pub struct SubringPt6Ctx {
    fwd: [[u64; C127_DEG]; C127_DEG],
    inv: [[u64; C127_DEG]; C127_DEG],
    ntt: NegacyclicNtt,
    garner_inv: [[u32; 6]; 6],
    primes: [Prime; 6],
}

impl Default for SubringPt6Ctx {
    fn default() -> Self {
        Self::new()
    }
}

impl SubringPt6Ctx {
    pub fn new() -> Self {
        let ring_full = crate::ring_fhe::RingCtx::new();
        let primes = PRIMES6_PT.map(Prime::new);
        let mut garner_inv = [[0u32; 6]; 6];
        for k in 0..6 {
            for j in 0..k {
                garner_inv[j][k] = primes[k].inv(PRIMES6_PT[j] % PRIMES6_PT[k]);
            }
        }
        Self { fwd: ring_full.fwd, inv: ring_full.inv, ntt: NegacyclicNtt::new(NY_PT, P61), garner_inv, primes }
    }

    pub fn primes_vec(&self) -> Vec<Prime> {
        self.primes.to_vec()
    }

    /// `fwd * x` per `Y`-slot for `x` given as residues mod `P61`, `[w][y]` row-major. Every product is below
    /// `P61^2 < 2^122`, so the 18-term sum stays in `u128` and reduces once.
    fn forward_slots(&self, x_res: &[u64]) -> Vec<u64> {
        let mut x_yw = vec![0u64; RING_N_PT];
        for (w, row) in x_res.chunks_exact(NY_PT).enumerate() {
            for (y, &v) in row.iter().enumerate() {
                x_yw[y * C127_DEG + w] = v;
            }
        }
        let mut out = vec![0u64; RING_N_PT];
        for (y, xr) in x_yw.chunks_exact(C127_DEG).enumerate() {
            for (l, f_row) in self.fwd.iter().enumerate() {
                let acc: u128 = f_row.iter().zip(xr).map(|(&f, &x)| (f as u128) * (x as u128)).sum();
                out[l * NY_PT + y] = self.ntt.ctx.to_mont(reduce_p61_u128(acc));
            }
        }
        out
    }

    pub fn eval_ternary(&self, s_signed: &[i8]) -> Vec<u64> {
        assert_eq!(s_signed.len(), RING_N_PT);
        let s_res: Vec<u64> = s_signed.iter().map(|&v| (v as i64 + ((v as i64 >> 63) & P61 as i64)) as u64).collect();
        let mut out = self.forward_slots(&s_res);
        for l in 0..C127_DEG {
            self.ntt.forward(&mut out[l * NY_PT..(l + 1) * NY_PT]);
        }
        out
    }

    /// Exact ring product `(s * x) mod Q_PT6` in `C_127^(7)[Y]/(Y^128+1)` via exact integer lift in `P61`
    /// (`|(s * x)_Z| <= 128 * 18 * 2 * (Q_PT6 / 2) = 4.03e17 < P61 / 2 = 1.14e18` -> zero P61 wrap!).
    pub fn mul_mod_qpt6(&self, s_eval: &[u64], x_qpt6: &[u64]) -> Vec<u64> {
        assert_eq!(x_qpt6.len(), RING_N_PT);
        // `fwd` entries are full-size residues mod `P61`, so the forward sums need a true reduction; the
        // `P61 / 2` bound above applies only to the integer product recovered after the inverse transform.
        let x_res: Vec<u64> = x_qpt6.iter().map(|&v| centered_qpt6_mod_p61(v)).collect();
        let mut e = self.forward_slots(&x_res);
        for l in 0..C127_DEG {
            self.ntt.forward(&mut e[l * NY_PT..(l + 1) * NY_PT]);
        }
        for (v, &sv) in e.iter_mut().zip(s_eval) {
            *v = self.ntt.ctx.mul(*v, sv);
        }
        for l in 0..C127_DEG {
            self.ntt.inverse(&mut e[l * NY_PT..(l + 1) * NY_PT]);
        }
        for v in &mut e {
            *v = self.ntt.ctx.from_mont(*v);
        }
        let mut out = vec![0u64; RING_N_PT];
        for y in 0..NY_PT {
            for w in 0..C127_DEG {
                let mut acc = 0u128;
                for l in 0..C127_DEG {
                    acc += (self.inv[w][l] as u128) * (e[l * NY_PT + y] as u128);
                }
                let p_rep = reduce_p61_u128(acc);
                let z_int = p_rep as i64 - (P61 as i64) * ((p_rep > P61 / 2) as i64);
                debug_assert!(z_int.unsigned_abs() <= RING_PRODUCT_BOUND, "ring product left its P61 / 2 lift window");
                out[w * NY_PT + y] = BQPT6.reduce_i64(z_int);
            }
        }
        out
    }

    #[inline]
    pub fn crt6_reconstruct(&self, res: &[u32; 6]) -> u64 {
        let mut v = *res;
        for j in 0..6 {
            let vj = v[j];
            for k in (j + 1)..6 {
                let f = &self.primes[k];
                v[k] = f.mul(f.sub(v[k], f.red(vj)), self.garner_inv[j][k]);
            }
        }
        let mut acc = v[5] as u64;
        for k in (0..5).rev() {
            acc = acc * (PRIMES6_PT[k] as u64) + (v[k] as u64);
        }
        acc
    }
}

/// A Tier-1 key (or one custodian's share of a joint key). Its fields are private so the row count cannot be
/// reset or the key copied into a fresh, uncounted one.
pub struct Pt6SecretKey {
    s_eval: Vec<u64>,
    l1_norm: usize,
    batches: BatchCounter,
    /// Ciphertext entries [`SeededPt6ActCt::encrypt`] produced under this key ([`PT6_SINGLE_KEY_ROW_CAP`]).
    rows_used: Arc<AtomicU64>,
}

impl Pt6SecretKey {
    /// The key's evaluations, read-only. The row caps bound what this module's encryptions emit under the key;
    /// whoever holds the key can always encrypt by hand, outside any count.
    pub fn s_eval(&self) -> &[u64] {
        &self.s_eval
    }
    pub fn l1_norm(&self) -> usize {
        self.l1_norm
    }
    pub fn rows_used(&self) -> u64 {
        self.rows_used.load(Ordering::SeqCst)
    }
    pub fn batches_issued(&self) -> u64 {
        self.batches.issued()
    }
}

pub fn keygen_pt6(ctx: &SubringPt6Ctx, seeds: &SeedSource) -> Pt6SecretKey {
    let seed = seeds.draw(b"pt6/keygen");
    for attempt in 0u32.. {
        let mut h = Ts::new(ds::KEYGEN);
        h.absorb(&seed).absorb(b"pt6_sk").absorb_u32(attempt);
        let mut st = h.reader();
        let mut l1 = 0usize;
        let s: Vec<i8> = (0..RING_N_PT)
            .map(|_| {
                let v = (st.next_mod(3) as i8) - 1;
                if v != 0 { l1 += 1; }
                v
            })
            .collect();
        if l1 <= 1720 {
            let s_eval = ctx.eval_ternary(&s);
            let rows_used = row_ledger(b"single", &[&s_eval]);
            return Pt6SecretKey { s_eval, l1_norm: l1, batches: BatchCounter::default(), rows_used };
        }
    }
    unreachable!()
}

/// Public `a`-column `col` of batch `batch` (`RING_N_PT` coefficients in `[0, Q_PT6)`).
fn expand_a_col(seed_a: &Digest, batch: u64, col: usize) -> Vec<u64> {
    let mut ha = Ts::new(ds::KEYGEN);
    ha.absorb(seed_a).absorb(b"pt6_a").absorb_u64(batch).absorb_u32(col as u32);
    let mut sta = ha.reader();
    (0..RING_N_PT).map(|_| sta.next_below(Q_PT6)).collect()
}

/// Tier-1 Seeded `ct x pub W` Ciphertext (`6` bytes/entry + `32 B` `seed_a` + `8 B` batch index on wire).
#[derive(Clone)]
pub struct SeededPt6ActCt {
    pub b_tok: usize,
    pub k: usize,
    pub seed_a: Digest,
    pub batch: u64,
    pub b_body: Vec<u64>, // B_tok x K in [0, Q_PT6) (`48`-bit packed = 6 bytes/entry on wire)
}

impl SeededPt6ActCt {
    pub fn wan_bytes(&self) -> usize {
        32 + 8 + 6 * self.b_body.len()
    }
    pub fn unseeded_wan_bytes(&self) -> usize {
        6 * (self.b_tok + RING_N_PT) * self.k
    }

    /// The `K` public `a`-columns this ciphertext was encrypted under.
    pub fn a_cols(&self) -> Vec<Vec<u64>> {
        par_map(self.k, |col| expand_a_col(&self.seed_a, self.batch, col))
    }

    pub fn encrypt(
        ctx: &SubringPt6Ctx,
        sk: &Pt6SecretKey,
        m_int8: &[i8],
        b_tok: usize,
        k: usize,
        seeds: &SeedSource,
    ) -> Result<Self, SampleCapExceeded> {
        assert!(b_tok <= RING_N_PT && m_int8.len() == b_tok * k);
        charge_rows(&sk.rows_used, (b_tok * k) as u64, PT6_SINGLE_KEY_ROW_CAP)?;
        let (seed_a, seed_e, batch) = (seeds.draw(b"pt6/seed_a"), seeds.draw(b"pt6/seed_e"), sk.batches.next());
        let cols = par_map(k, |col| {
            let sa = ctx.mul_mod_qpt6(&sk.s_eval, &expand_a_col(&seed_a, batch, col));
            let mut he = Ts::new(ds::NOISE);
            he.absorb(&seed_e).absorb(b"pt6_e_col").absorb(&seed_a).absorb_u64(batch).absorb_u32(col as u32);
            let mut ste = he.reader();
            (0..b_tok)
                .map(|row| {
                    let e = (ste.next_mod(3) as i128) - 1;
                    let msg = (m_int8[row * k + col] as i128) * (DELTA_PT6 as i128);
                    (msg + e - (sa[row] as i128)).rem_euclid(Q_PT6 as i128) as u64
                })
                .collect::<Vec<u64>>()
        });
        let mut b_body = vec![0u64; b_tok * k];
        for (col, bcol) in cols.iter().enumerate() {
            for row in 0..b_tok {
                b_body[row * k + col] = bcol[row];
            }
        }
        Ok(Self { b_tok, k, seed_a, batch, b_body })
    }

    pub fn expand_6planes(&self, pad_multiple: usize) -> (Vec<Vec<u8>>, usize) {
        let rows_pad = (self.b_tok + RING_N_PT).div_ceil(pad_multiple) * pad_multiple;
        let len = rows_pad * self.k;
        let mut planes = vec![vec![0u8; len]; 6];
        let a_cols = self.a_cols();
        for idx in 0..self.b_tok * self.k {
            let v = self.b_body[idx];
            for (t, &p) in PRIMES6_PT.iter().enumerate() {
                planes[t][idx] = (v % (p as u64)) as u8;
            }
        }
        for (col, acol) in a_cols.iter().enumerate() {
            for (l, &v) in acol.iter().enumerate() {
                let dst = (self.b_tok + l) * self.k + col;
                for (t, &p) in PRIMES6_PT.iter().enumerate() {
                    planes[t][dst] = (v % (p as u64)) as u8;
                }
            }
        }
        (planes, rows_pad)
    }

    /// The miner's stacked left operand `[B; A_cols; 0]` (`rows >= b_tok + RING_N_PT` rows, `K` columns), centered
    /// to `|v| <= (Q_PT6 - 1) / 2`: the `A` of the integer settlement.
    pub fn stacked_centered(&self, rows: usize) -> Vec<i64> {
        assert!(rows >= self.b_tok + RING_N_PT);
        let k = self.k;
        let cen = |v: u64| v as i64 - (Q_PT6 as i64) * ((v > Q_PT6 / 2) as i64);
        let mut out = vec![0i64; rows * k];
        for (dst, &v) in out.iter_mut().zip(&self.b_body) {
            *dst = cen(v);
        }
        for (col, acol) in self.a_cols().iter().enumerate() {
            for (l, &v) in acol.iter().enumerate() {
                out[(self.b_tok + l) * k + col] = cen(v);
            }
        }
        out
    }

    /// Checks that `settled` is the integer settlement of exactly this ciphertext's stacked operand (any zero
    /// padding) times `w_int8`; returns the settled `(rows, N)` and `Y mod Q_PT6` for the unpadded rows.
    fn settled_phase(&self, settled: &Settled<Vec<i128>>, w_int8: &[i8]) -> Result<(usize, Vec<u64>), SettlementMismatch> {
        let st = settled.statement();
        let raw_rows = self.b_tok + RING_N_PT;
        if st.relation != SettledRelation::IntegerGemm || st.k != self.k || st.m < raw_rows || st.a_abs_max != Q_PT6 / 2
            || w_int8.len() != self.k * st.n
        {
            return Err(SettlementMismatch::Shape);
        }
        if weight_digest_i8(w_int8, self.k, st.n) != st.w_digest {
            return Err(SettlementMismatch::Weight);
        }
        if signed_operand_digest(&self.stacked_centered(st.m), st.m, self.k, st.a_abs_max) != st.a_digest {
            return Err(SettlementMismatch::Ciphertext);
        }
        // `|Y| <= K * (Q_PT6 - 1) / 2 * 127 < 2^96`, inside the Barrett input range.
        let y = settled.value();
        Ok((st.n, par_map(raw_rows * st.n, |idx| BQPT6.reduce_i128(y[idx]))))
    }

    /// Single-key decryption of a settled `Y = [B; A_cols; 0] * W`. Refuses a token whose statement is not this
    /// ciphertext times `w_int8` before any key work.
    pub fn decrypt_6planes(
        &self, ctx: &SubringPt6Ctx, sk: &Pt6SecretKey, settled: &Settled<Vec<i128>>, w_int8: &[i8],
    ) -> Result<(Vec<i64>, u64), SettlementMismatch> {
        let (n, c_q) = self.settled_phase(settled, w_int8)?;
        let sa_cols = par_map(n, |j| {
            let ca: Vec<u64> = (0..RING_N_PT).map(|l| c_q[(self.b_tok + l) * n + j]).collect();
            ctx.mul_mod_qpt6(&sk.s_eval, &ca)
        });
        let mut out = vec![0i64; self.b_tok * n];
        let mut max_err = 0u64;
        let half = Q_PT6 / 2;
        let d = DELTA_PT6 as i128;
        for i in 0..self.b_tok {
            for j in 0..n {
                let ph = (c_q[i * n + j] + sa_cols[j][i]) % Q_PT6;
                let centered = if ph > half { (ph as i128) - (Q_PT6 as i128) } else { ph as i128 };
                let msg = if centered >= 0 { (centered + d / 2) / d } else { (centered - d / 2) / d };
                let err = (centered - msg * d).unsigned_abs() as u64;
                max_err = max_err.max(err);
                out[i * n + j] = msg as i64;
            }
        }
        Ok((out, max_err))
    }
}

fn powmod_p61(mut base: u64, mut exp: u64) -> u64 {
    let mut acc = 1u64;
    while exp > 0 {
        if exp & 1 == 1 {
            acc = mul_p61(acc, base);
        }
        base = mul_p61(base, base);
        exp >>= 1;
    }
    acc
}

/// Three custodian key shares `s = s_0 + s_1 + s_2` plus the joint key's batch counter.
/// Each share comes from its own seed ([`keygen_pt6_share`]); no seed or party determines `s`.
pub struct Pt6CustodianKeys {
    shares: [Pt6SecretKey; 3],
    batches: BatchCounter,
    /// Ciphertext entries encrypted under the joint key ([`PT6_JOINT_KEY_ROW_CAP`]).
    rows_used: Arc<AtomicU64>,
}

impl Pt6CustodianKeys {
    pub fn share_l1_norms(&self) -> [usize; 3] {
        self.shares.each_ref().map(|s| s.l1_norm)
    }
    pub fn rows_used(&self) -> u64 {
        self.rows_used.load(Ordering::SeqCst)
    }
    pub fn batches_issued(&self) -> u64 {
        self.batches.issued()
    }
}

/// Custodian `party`'s key share from its own seed alone: uniform ternary `s_p in {-1, 0, 1}^{2304}`
/// ([`pt6_ternary`]), unfiltered, so the estimator's pmf is the sampler's exactly.
pub fn keygen_pt6_share(ctx: &SubringPt6Ctx, party: usize, own_seed: &Digest) -> Pt6SecretKey {
    let mut h = Ts::new(ds::KEYGEN);
    h.absorb(own_seed).absorb(b"pt6_3pc_sk_u3").absorb_u32(party as u32);
    let mut st = h.reader();
    let s: Vec<i8> = (0..RING_N_PT).map(|_| pt6_ternary(&mut st)).collect();
    let l1 = s.iter().filter(|&&v| v != 0).count();
    let s_eval = ctx.eval_ternary(&s);
    let rows_used = row_ledger(b"single", &[&s_eval]);
    Pt6SecretKey { s_eval, l1_norm: l1, batches: BatchCounter::default(), rows_used }
}

/// The three custodians' independent [`keygen_pt6_share`] calls, one seed each (single-process simulation).
pub fn keygen_pt6_3custodian(ctx: &SubringPt6Ctx, seeds: &SeedSource) -> Pt6CustodianKeys {
    let own = seeds.draw3(b"pt6-3pc/keygen");
    let shares: [Pt6SecretKey; 3] = std::array::from_fn(|p| keygen_pt6_share(ctx, p, &own[p]));
    let rows_used = row_ledger(b"joint", &[&shares[0].s_eval, &shares[1].s_eval, &shares[2].s_eval]);
    Pt6CustodianKeys { shares, batches: BatchCounter::default(), rows_used }
}

/// Joint-rounding constants shared by every 3-custodian distributed decryption over `Z_{Q_PT6}`.
pub const H_QPT6: u64 = (Q_PT6 - 1) / 2;
pub const DEC_M_BIAS: u64 = 40_000_000;
const DEC_OFFSET_QPT6: u64 = DEC_M_BIAS * DELTA_PT6 + (DELTA_PT6 / 4);
/// Integer messages `m` with `DEC_MSG_MIN <= m <= DEC_MSG_MAX` keep `Delta * m + OFFSET + e` inside `[0, H_QPT6)`
/// for every rounding noise `e in [-Delta/4, Delta/4)`, where the joint unwrap is exact for every dealer pad.
/// Outside it the unwrap fails with probability growing to 1 with the distance from the window.
pub const DEC_MSG_MIN: i64 = -(DEC_M_BIAS as i64);
pub const DEC_MSG_MAX: i64 = ((H_QPT6 - DELTA_PT6 / 2) / DELTA_PT6) as i64 - DEC_M_BIAS as i64;
/// Width of the integer masks splitting the dealer's `r_lo < H_QPT6` and wrap bit between custodians `a`, `b`.
pub const DEC_RLO_MASK_BITS: u32 = 96;
pub const DEC_BIT_MASK_BITS: u32 = 52;
/// Largest admissible per-call decryption failure probability (`log2`, union over all entries).
pub const DEC_FAIL_LOG2_MAX: f64 = -64.0;

const _: () = {
    assert!(DEC_MSG_MAX > 0);
    assert!(DEC_OFFSET_QPT6 >= DEC_M_BIAS * DELTA_PT6 + DELTA_PT6 / 4);
    // `x_pos_a = z_open - r_lo_a + bit_a * k_coeff` stays far inside `i128`.
    assert!((DEC_BIT_MASK_BITS - 1) + 48 < 125 && DEC_RLO_MASK_BITS < 125);
};

const fn bit_len(x: u64) -> u32 {
    64 - x.leading_zeros()
}

/// Every integer (non-modular) mask split in the joint rounding: `(name, mask_bits, value_bits)`.
/// The statistical distance of the revealed share from uniform is `<= 2^(value_bits - mask_bits)`.
pub const DEC_INTEGER_MASK_SPLITS: [(&str, u32, u32); 2] = [
    ("r_lo", DEC_RLO_MASK_BITS, bit_len(H_QPT6 - 1)),
    ("wrap_bit", DEC_BIT_MASK_BITS, bit_len(1)),
];

/// Hoeffding bound (`log2`) on `Pr[|sum_k w_k e_k| >= Delta/4]` for one output entry, with `K` independent
/// zero-mean 3-custodian noise terms `|e_k| <= 3` and `INT8` weights `|w_k| <= 127`.
pub fn dec_noise_tail_log2(k: usize) -> f64 {
    let t = (DELTA_PT6 / 4 - 1) as f64;
    let width = 2.0 * 3.0 * 127.0;
    1.0 - 2.0 * t * t / ((k as f64) * width * width) / std::f64::consts::LN_2
}

/// Largest `|e|` of one 3-custodian noise coordinate: three ternary draws summed.
pub const DEC_3C_NOISE_ABS_MAX: u64 = 3;
/// Largest `|w|` of an `INT8` weight.
pub const DEC_INT8_ABS_MAX: u64 = 127;

/// Largest `K` whose worst-case 3-custodian rounding noise `3 * 127 * K` stays below `Delta / 4`, the side
/// condition of `worstcase_correct` in `lean/Hfhss/ThreeCustodianNoise.lean`. At `Delta = 2^20` this is `688`,
/// below both qwen35 widths (`1024`, `3584`), so the shipped path relies on [`assert_dec_noise_budget`].
pub const fn dec_worstcase_max_k(delta_bits: u32) -> usize {
    (((1u64 << delta_bits) / 4 - 1) / (DEC_3C_NOISE_ABS_MAX * DEC_INT8_ABS_MAX)) as usize
}

/// `true` iff every `K`-term 3-custodian `INT8` decryption at `Delta = 2^delta_bits` rounds exactly for every noise
/// draw and every dealer pad (message inside the window).
pub const fn dec_worstcase_ok(k: usize, delta_bits: u32) -> bool {
    k <= dec_worstcase_max_k(delta_bits)
}

/// Release-mode guard: refuse a distributed decryption whose union failure bound exceeds `2^DEC_FAIL_LOG2_MAX`.
pub fn assert_dec_noise_budget(k: usize, entries: usize) {
    let fail = dec_noise_tail_log2(k) + (entries.max(1) as f64).log2();
    assert!(fail <= DEC_FAIL_LOG2_MAX, "3-custodian rounding failure bound 2^{fail:.1} > 2^{DEC_FAIL_LOG2_MAX} at K = {k}");
}

fn signed_mask(st: &mut FieldStream, bits: u32) -> i128 {
    let lo = st.next_u64() as u128;
    let hi = st.next_u64() as u128;
    let v = ((hi << 64) | lo) & ((1u128 << bits) - 1);
    (v as i128) - (1i128 << (bits - 1))
}

/// Public parameters of one rotating-dealer joint rounding `Z_Q -> Z -> F_{p61}` (`Q` odd, `Delta = 2^delta_bits`).
/// Custodian shares of `phase + offset` (`offset = m_bias * Delta + Delta / 4`) become `Fp61` shares of
/// `floor((phase + offset) / Delta) - m_bias`, exact whenever `phase = Delta * m + e` with `|e| < Delta / 4` and
/// `msg_min() <= m <= msg_max()`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct JointRoundParams {
    pub q: u64,
    pub h: u64,
    pub delta_bits: u32,
    pub m_bias: u64,
    pub inv_delta_p61: u64,
}

impl JointRoundParams {
    pub fn new(q: u64, delta_bits: u32, m_bias: u64) -> Self {
        assert!(q % 2 == 1 && q < (1u64 << 62), "Q must be odd and below 2^62");
        assert!((2..=40).contains(&delta_bits));
        let h = (q - 1) / 2;
        let delta = 1u64 << delta_bits;
        assert!(delta < h && (m_bias as u128) * (delta as u128) + (delta as u128) < h as u128, "empty message window");
        // `x_pos_a = z_open - r_lo_a + bit_a * k_coeff` stays far inside `i128`.
        assert!((DEC_BIT_MASK_BITS - 1) + bit_len(h) < 125 && DEC_RLO_MASK_BITS < 125 && bit_len(h) + 40 < DEC_RLO_MASK_BITS);
        let inv_delta_p61 = powmod_p61(delta, P61 - 2);
        debug_assert_eq!(mul_p61(delta, inv_delta_p61), 1);
        Self { q, h, delta_bits, m_bias, inv_delta_p61 }
    }

    /// The 6-plane `Q_PT6`, `Delta = 2^20` instance used by `SeededPt6ActCt` and `CompactMlweActCt`.
    pub fn pt6() -> Self {
        Self::new(Q_PT6, 20, DEC_M_BIAS)
    }

    /// Worst-case parameters for a `K`-term 3-custodian `INT8` decryption over `Q_PT6`: the smallest
    /// `Delta = 2^db >= 2^20` with `3 * 127 * K < Delta / 4` ([`dec_worstcase_max_k`]) and the centred window
    /// `bias = ((h - Delta/2) / Delta) / 2` (`pt6_3c_worstcase_delta21` / `_delta23` in
    /// `lean/Hfhss/ThreeCustodianNoise.lean` for `K <= 1376` / `K <= 5504`).
    pub fn worstcase_3c(k: usize) -> Self {
        let db = (20..=30).find(|&db| dec_worstcase_ok(k, db)).expect("no Delta <= 2^30 covers this K in the worst case");
        let delta = 1u64 << db;
        let window = (H_QPT6 - delta / 2) / delta;
        Self::new(Q_PT6, db, window / 2)
    }

    pub const fn delta(&self) -> u64 {
        1u64 << self.delta_bits
    }

    pub const fn offset(&self) -> u64 {
        self.m_bias * self.delta() + self.delta() / 4
    }

    pub const fn msg_min(&self) -> i64 {
        -(self.m_bias as i64)
    }

    pub const fn msg_max(&self) -> i64 {
        ((self.h - self.delta() / 2) / self.delta()) as i64 - self.m_bias as i64
    }

    /// Add the public rounding offset to custodian 0's share of the phase.
    pub fn offset_share0(&self, x: u64) -> u64 {
        ((x as u128 + self.offset() as u128) % (self.q as u128)) as u64
    }

    /// One entry: custodian shares `u_arr` of `phase + offset` (each in `[0, Q)`) become `Fp61` shares of
    /// `floor((phase + offset) / Delta) - m_bias`. `stq` and `stp` hold the dealer's correlated randomness.
    pub fn round_entry(&self, idx: usize, u_arr: [u64; 3], stq: &mut FieldStream, stp: &mut FieldStream) -> [u64; 3] {
        let (q, h, db) = (self.q, self.h, self.delta_bits);
        let (lo_mask, full_mask) = ((1u64 << (db - 1)) - 1, (1u64 << db) - 1);
        let (d, a, b) = (idx % 3, (idx + 1) % 3, (idx + 2) % 3);
        let r_lo = stq.next_below(h);
        let bit = stq.next_u64() & 1;
        let pad_q = r_lo + bit * (h + 1);
        let pad_d = stq.next_below(q);
        let pad_a = stq.next_below(q);
        let pad_b = ((pad_q as i128 - pad_d as i128 - pad_a as i128).rem_euclid(q as i128)) as u64;
        let r_lo_a = signed_mask(stq, DEC_RLO_MASK_BITS);
        let r_lo_b = (r_lo as i128) - r_lo_a;
        let bit_a = signed_mask(stq, DEC_BIT_MASK_BITS);
        let bit_b = (bit as i128) - bit_a;

        let z_d = (u_arr[d] + pad_d) % q;
        let z_a = (u_arr[a] + pad_a) % q;
        let z_b = (u_arr[b] + pad_b) % q;
        let z_open = (z_d + z_a + z_b) % q;
        let k_coeff: i128 = if z_open >= h { -((h + 1) as i128) } else { h as i128 };
        let x_pos_a: i128 = (z_open as i128) - r_lo_a + bit_a * k_coeff;
        let x_pos_b: i128 = -r_lo_b + bit_b * k_coeff;

        // Shares of `x mod Delta` (top bit known to be 0) through a masked opening mod `2^delta_bits`.
        let r_low = stp.next_u64() & lo_mask;
        let b_low = stp.next_u64() & 1;
        let pad_low = (r_low + (b_low << (db - 1))) & full_mask;
        let p_low_a = stp.next_u64() & full_mask;
        let p_low_b = pad_low.wrapping_sub(p_low_a) & full_mask;
        let ring = 1i128 << db;
        let z_low = ((x_pos_a.rem_euclid(ring) as u64 + p_low_a) + (x_pos_b.rem_euclid(ring) as u64 + p_low_b)) & full_mask;
        let u_low = z_low & lo_mask;
        let z_top = (z_low >> (db - 1)) & 1;
        let r_low_a = stp.next_below(P61);
        let r_low_b = sub_p61(r_low, r_low_a);
        let b_low_a = stp.next_below(P61);
        let b_low_b = sub_p61(b_low, b_low_a);
        let c_a = if z_top == 0 { b_low_a } else { sub_p61(1, b_low_a) };
        let c_b = if z_top == 0 { b_low_b } else { sub_p61(0, b_low_b) };
        let half = 1u64 << (db - 1);
        let e_pos_a = sub_p61(add_p61(u_low, mul_p61(half, c_a)), r_low_a);
        let e_pos_b = sub_p61(mul_p61(half, c_b), r_low_b);

        let xp_a = x_pos_a.rem_euclid(P61 as i128) as u64;
        let xp_b = x_pos_b.rem_euclid(P61 as i128) as u64;
        let mb_a = mul_p61(sub_p61(xp_a, e_pos_a), self.inv_delta_p61);
        let mb_b = mul_p61(sub_p61(xp_b, e_pos_b), self.inv_delta_p61);
        let zm0 = stp.next_below(P61);
        let zm1 = stp.next_below(P61);
        let mut out = [0u64; 3];
        out[a] = add_p61(sub_p61(mb_a, self.m_bias), zm0);
        out[b] = add_p61(mb_b, zm1);
        out[d] = sub_p61(0, add_p61(zm0, zm1));
        out
    }
}

/// Per-call dealer mask seed bound to the ciphertext it decrypts.
pub(crate) fn dec_mask_seed(seeds: &SeedSource, label: &[u8], seed_a: &Digest, batch: u64) -> Digest {
    let base = seeds.draw(label);
    let mut h = Ts::new(ds::NOISE);
    h.absorb(&base).absorb(label).absorb(seed_a).absorb_u64(batch);
    h.digest()
}

impl SeededPt6ActCt {
    /// 3-Custodian Threshold RLWE Encryption from additive shares `m_shares[idx][0..3]` (`sum == m_int`):
    /// custodian `p` computes `b_p = m_sh_p * Delta - s_p * a + e_p (mod Q_PT6)` with its own noise seed.
    pub fn encrypt_3custodian_shares(
        ctx: &SubringPt6Ctx,
        keys: &Pt6CustodianKeys,
        m_shares: &[[i64; 3]],
        b_tok: usize,
        k: usize,
        seeds: &SeedSource,
    ) -> Result<Self, SampleCapExceeded> {
        Self::encrypt_3custodian_shares_with(ctx, keys, m_shares, b_tok, k, seeds, &JointRoundParams::pt6())
    }

    /// [`Self::encrypt_3custodian_shares`] with message scale `jr.delta()`; decrypt with the same `jr`.
    pub fn encrypt_3custodian_shares_with(
        ctx: &SubringPt6Ctx,
        keys: &Pt6CustodianKeys,
        m_shares: &[[i64; 3]],
        b_tok: usize,
        k: usize,
        seeds: &SeedSource,
        jr: &JointRoundParams,
    ) -> Result<Self, SampleCapExceeded> {
        assert!(b_tok <= RING_N_PT && m_shares.len() == b_tok * k);
        assert_eq!(jr.q, Q_PT6);
        charge_rows(&keys.rows_used, (b_tok * k) as u64, PT6_JOINT_KEY_ROW_CAP)?;
        let delta = jr.delta() as i128;
        let (seed_a, seed_e, batch) = (seeds.draw(b"pt6-3pc/seed_a"), seeds.draw3(b"pt6-3pc/seed_e"), keys.batches.next());
        let cols = par_map(k, |col| {
            let a_col = expand_a_col(&seed_a, batch, col);
            let mut b_col = vec![0u64; b_tok];
            for p in 0..3 {
                let sa_p = ctx.mul_mod_qpt6(&keys.shares[p].s_eval, &a_col);
                let mut he = Ts::new(ds::NOISE);
                he.absorb(&seed_e[p]).absorb(b"pt6_3pc_e").absorb_u32(p as u32).absorb(&seed_a).absorb_u64(batch).absorb_u32(col as u32);
                let mut ste = he.reader();
                for (row, dst) in b_col.iter_mut().enumerate() {
                    let e_p = pt6_ternary(&mut ste) as i128;
                    let msg_p = (m_shares[row * k + col][p] as i128) * delta;
                    // `|msg_p| < 2^(64 + 30)`, inside the `2^96` Barrett range.
                    let part = BQPT6.reduce_i128(msg_p + e_p - (sa_p[row] as i128));
                    let sum = *dst + part;
                    *dst = if sum >= Q_PT6 { sum - Q_PT6 } else { sum };
                }
            }
            b_col
        });
        let mut b_body = vec![0u64; b_tok * k];
        for (col, bcol) in cols.iter().enumerate() {
            for row in 0..b_tok {
                b_body[row * k + col] = bcol[row];
            }
        }
        Ok(Self { b_tok, k, seed_a, batch, b_body })
    }

    /// 3-Custodian Distributed Decryption (`c_b + s_p * c_a` + rotating-dealer `Z_{Q_PT6} -> Z -> F_{p61}`
    /// joint rounding) to 3-of-3 `Fp61` shares of the message, for messages in `[DEC_MSG_MIN, DEC_MSG_MAX]`, of a
    /// settled `Y = [B; A_cols; 0] * W`. Refuses a token whose statement is not this ciphertext times `w_int8`
    /// before any custodian work.
    pub fn distributed_decrypt_6planes_3pc(
        &self,
        ctx: &SubringPt6Ctx,
        keys: &Pt6CustodianKeys,
        settled: &Settled<Vec<i128>>,
        w_int8: &[i8],
        seeds: &SeedSource,
    ) -> Result<Vec<[u64; 3]>, SettlementMismatch> {
        self.distributed_decrypt_6planes_3pc_with(ctx, keys, settled, w_int8, seeds, &JointRoundParams::pt6())
    }

    /// [`Self::distributed_decrypt_6planes_3pc`] for a ciphertext encrypted with scale `jr.delta()`. When
    /// `dec_worstcase_ok(K, jr.delta_bits)` the rounding is exact for every noise draw and dealer pad (messages in
    /// `[jr.msg_min(), jr.msg_max()]`); otherwise the statistical guard must hold.
    #[allow(clippy::too_many_arguments)]
    pub fn distributed_decrypt_6planes_3pc_with(
        &self,
        ctx: &SubringPt6Ctx,
        keys: &Pt6CustodianKeys,
        settled: &Settled<Vec<i128>>,
        w_int8: &[i8],
        seeds: &SeedSource,
        jr: &JointRoundParams,
    ) -> Result<Vec<[u64; 3]>, SettlementMismatch> {
        let (n, c_q) = self.settled_phase(settled, w_int8)?;
        assert_eq!(jr.q, Q_PT6);
        if !dec_worstcase_ok(self.k, jr.delta_bits) {
            assert_eq!(jr.delta_bits, 20, "statistical guard is calibrated for Delta = 2^20");
            assert_dec_noise_budget(self.k, self.b_tok * n);
        }
        let mask_seed = dec_mask_seed(seeds, b"pt6-3pc/dec-mask", &self.seed_a, self.batch);

        let sa_by_col = par_map(n, |j| {
            let ca: Vec<u64> = (0..RING_N_PT).map(|l| c_q[(self.b_tok + l) * n + j]).collect();
            [
                ctx.mul_mod_qpt6(&keys.shares[0].s_eval, &ca),
                ctx.mul_mod_qpt6(&keys.shares[1].s_eval, &ca),
                ctx.mul_mod_qpt6(&keys.shares[2].s_eval, &ca),
            ]
        });

        // One `TurboSHAKE256` reader pair per 64 entries.
        let mut out = vec![[0u64; 3]; self.b_tok * n];
        par_chunks_mut(&mut out, 64, |blk, chunk| {
            let mut hq = Ts::new(ds::NOISE);
            hq.absorb(&mask_seed).absorb(b"pt6_dist_qpt6_blk").absorb_u64(blk as u64);
            let mut stq = hq.reader();
            let mut hp = Ts::new(ds::NOISE);
            hp.absorb(&mask_seed).absorb(b"pt6_dist_po2_blk").absorb_u64(blk as u64);
            let mut stp = hp.reader();
            for (off, dst) in chunk.iter_mut().enumerate() {
                let idx = blk * 64 + off;
                let (i, j) = (idx / n, idx % n);
                let ph = c_q[idx] + sa_by_col[j][0][i];
                let u_arr = [jr.offset_share0(if ph >= Q_PT6 { ph - Q_PT6 } else { ph }), sa_by_col[j][1][i], sa_by_col[j][2][i]];
                *dst = jr.round_entry(idx, u_arr, &mut stq, &mut stp);
            }
        });
        Ok(out)
    }
}

#[cfg(test)]
mod worstcase_noise_tests {
    //! Pinned to `lean/Hfhss/ThreeCustodianNoise.lean`: same `Q_PT6`, `Delta`, bias, window and `K` bounds, and the
    //! real [`JointRoundParams::round_entry`] driven with the worst admissible 3-custodian noise.
    use super::*;

    fn stream(label: &[u8], seed: u64) -> FieldStream {
        let mut h = Ts::new(ds::NOISE);
        h.absorb(label).absorb_u64(seed);
        h.reader()
    }

    /// Rounds `Delta m + e` through `round_entry` with dealer randomness `seed`; returns the reconstructed output.
    fn round_once(jr: &JointRoundParams, m: i64, e: i64, seed: u64) -> u64 {
        let phase = (jr.delta() as i128) * (m as i128) + e as i128;
        let ph_q = phase.rem_euclid(jr.q as i128) as u64;
        let mut su = stream(b"wc/u", seed);
        let (u1, u2) = (su.next_below(jr.q), su.next_below(jr.q));
        let u0 = ((ph_q as i128 - u1 as i128 - u2 as i128).rem_euclid(jr.q as i128)) as u64;
        let u_arr = [jr.offset_share0(u0), u1, u2];
        let (mut stq, mut stp) = (stream(b"wc/q", seed), stream(b"wc/p", seed));
        let out = jr.round_entry(seed as usize, u_arr, &mut stq, &mut stp);
        add_p61(add_p61(out[0], out[1]), out[2])
    }

    fn fp(m: i64) -> u64 {
        if m < 0 { P61 - (-m) as u64 } else { m as u64 }
    }

    fn messages(jr: &JointRoundParams) -> [i64; 5] {
        [jr.msg_min(), -1, 0, 1, jr.msg_max()]
    }

    /// Worst-case noise of `k` terms, both signs.
    fn worst(k: usize) -> [i64; 2] {
        let e = (DEC_3C_NOISE_ABS_MAX * DEC_INT8_ABS_MAX) as i64 * k as i64;
        [e, -e]
    }

    const PADS: u64 = 256;
    /// Pads searched by the tooth: the wrong-pad window is a few hundred values out of `Delta / 2`.
    const POS_PADS: u64 = 1 << 18;

    #[test]
    fn constants_match_lean() {
        assert_eq!(Q_PT6, 175_107_974_924_611);
        assert_eq!(H_QPT6, 87_553_987_462_305); // hPt6_value
        let jr = JointRoundParams::pt6();
        assert_eq!((jr.msg_min(), jr.msg_max()), (-40_000_000, 43_497_988)); // pt6Bias, pt6MsgMax_value
        assert_eq!(dec_worstcase_max_k(20), 688); // pt6_3c_worstcase_correct, tooth_pt6_3c_side_condition_k689
        assert_eq!(dec_worstcase_max_k(21), 1376); // pt6_3c_worstcase_delta21
        assert_eq!(dec_worstcase_max_k(23), 5504); // pt6_3c_worstcase_delta23
        assert!(!dec_worstcase_ok(1024, 20) && !dec_worstcase_ok(3584, 20)); // tooth_pt6_3c_side_condition_qwen35
        assert!(dec_worstcase_ok(1024, 21) && dec_worstcase_ok(3584, 23));
        let j21 = JointRoundParams::new(Q_PT6, 21, 20_874_497);
        let j23 = JointRoundParams::new(Q_PT6, 23, 5_218_624);
        assert_eq!((j21.msg_min(), j21.msg_max()), (-20_874_497, 20_874_497)); // d21Bias
        assert_eq!((j23.msg_min(), j23.msg_max()), (-5_218_624, 5_218_624)); // d23Bias
    }

    #[test]
    fn worst_case_noise_rounds_exactly_at_the_bound() {
        for (jr, k) in [
            (JointRoundParams::pt6(), dec_worstcase_max_k(20)),
            (JointRoundParams::new(Q_PT6, 21, 20_874_497), dec_worstcase_max_k(21)),
            (JointRoundParams::new(Q_PT6, 23, 5_218_624), dec_worstcase_max_k(23)),
        ] {
            for e in worst(k) {
                for m in messages(&jr) {
                    for seed in 0..PADS {
                        assert_eq!(round_once(&jr, m, e, seed), fp(m), "delta 2^{} K {k} e {e} m {m} pad {seed}", jr.delta_bits);
                    }
                }
            }
        }
    }

    /// Tooth: one term past the bound, the same real rounding returns a wrong message for some dealer pad, for
    /// both signs of the noise, at `Delta = 2^20` (`K = 689`, below either qwen35 width) and at the raised `Delta`.
    #[test]
    fn tooth_one_term_past_the_bound_rounds_wrong() {
        for (jr, k) in [
            (JointRoundParams::pt6(), dec_worstcase_max_k(20) + 1),
            (JointRoundParams::new(Q_PT6, 21, 20_874_497), dec_worstcase_max_k(21) + 1),
            (JointRoundParams::new(Q_PT6, 23, 5_218_624), dec_worstcase_max_k(23) + 1),
        ] {
            // `|e|` exceeds `Delta / 4 - 1` by `over`; the low step goes wrong exactly for the pads whose `r_low` falls in
            // a window of `over` values out of `Delta / 2` (either `b_low`), so the count is about `PADS * over / (Delta/2)`.
            let over = (DEC_3C_NOISE_ABS_MAX * DEC_INT8_ABS_MAX) as f64 * k as f64 - (jr.delta() / 4 - 1) as f64;
            let expect = POS_PADS as f64 * over / (jr.delta() / 2) as f64;
            for e in worst(k) {
                let wrong = (0..POS_PADS).filter(|&seed| round_once(&jr, 0, e, seed) != 0).count() as f64;
                assert!(wrong >= 1.0 && wrong > expect / 3.0 && wrong < expect * 3.0, "delta 2^{} K {k} e {e}: {wrong} of {POS_PADS} pads wrong, expected about {expect:.1}", jr.delta_bits);
            }
        }
    }

    /// `worstcase_3c` picks the proved parameter sets for the qwen35 widths.
    #[test]
    fn worstcase_params_for_qwen35_widths() {
        let (g, d) = (JointRoundParams::worstcase_3c(1024), JointRoundParams::worstcase_3c(3584));
        assert_eq!((g.delta_bits, g.msg_min(), g.msg_max()), (21, -20_874_497, 20_874_497)); // pt6_3c_worstcase_delta21
        assert_eq!((d.delta_bits, d.msg_min(), d.msg_max()), (23, -5_218_624, 5_218_624)); // pt6_3c_worstcase_delta23
        assert_eq!(JointRoundParams::worstcase_3c(688).delta_bits, 20);
        assert_eq!(JointRoundParams::worstcase_3c(689).delta_bits, 21);
    }

    /// End to end at `K = 1024` under `worstcase_3c`: real 3-custodian encryption at `Delta = 2^21`, the exact
    /// integer product settled, and the distributed decryption with the matching parameters returns every message,
    /// including both window edges. Decrypting the same ciphertext with the `Delta = 2^20` parameters (tooth) does
    /// not.
    #[test]
    fn worstcase_delta_round_trip_at_k1024() {
        use crate::proof_freivalds::settle_integer_gemm;
        let ctx = SubringPt6Ctx::new();
        let seeds = SeedSource::FixedForBenchmark(b"pt6-wc-round-trip");
        let keys = keygen_pt6_3custodian(&ctx, &seeds);
        let (b_tok, k, n) = (4usize, 1024usize, 3usize);
        let jr = JointRoundParams::worstcase_3c(k);
        // Column 0 reads x[.., 0] (window edges), column 1 sums a +-1 pattern, column 2 is a spread of INT8 weights.
        let edges = [jr.msg_min(), jr.msg_max(), -1, 0];
        let mut st = stream(b"wc/rt", 0);
        let x: Vec<i64> = (0..b_tok * k).map(|idx| if idx % k == 0 { edges[idx / k] } else { (st.next_below(2001) as i64) - 1000 }).collect();
        let w: Vec<i8> = (0..k * n).map(|idx| match idx % n {
            0 => (idx / n == 0) as i8,
            1 => if idx / n == 0 { 0 } else if (idx / n) % 2 == 0 { 1 } else { -1 },
            _ => if idx / n == 0 { 0 } else { ((idx * 37) % 255) as i8 / 8 },
        }).collect();
        let want: Vec<i64> = (0..b_tok * n).map(|o| (0..k).map(|c| x[(o / n) * k + c] * w[c * n + o % n] as i64).sum()).collect();
        for &m in &want {
            assert!(m >= jr.msg_min() && m <= jr.msg_max(), "test message {m} outside the window");
        }
        let shares: Vec<[i64; 3]> = x.iter().map(|&v| {
            let (a, b) = ((st.next_u64() >> 22) as i64 - (1 << 41), (st.next_u64() >> 22) as i64 - (1 << 41));
            [a, b, v - a - b]
        }).collect();
        let ct = SeededPt6ActCt::encrypt_3custodian_shares_with(&ctx, &keys, &shares, b_tok, k, &seeds, &jr).unwrap();
        let rows = b_tok + RING_N_PT;
        let a = ct.stacked_centered(rows);
        let prod: Vec<i128> = (0..rows * n).map(|o| (0..k).map(|c| a[(o / n) * k + c] as i128 * w[c * n + o % n] as i128).sum()).collect();
        let settled = settle_integer_gemm(&a, &w, &prod, rows, k, n, Q_PT6 / 2, &[7u8; 32]).expect("honest product settles");
        let out = ct.distributed_decrypt_6planes_3pc_with(&ctx, &keys, &settled, &w, &seeds, &jr).expect("own token");
        let got: Vec<u64> = out.iter().map(|s| add_p61(add_p61(s[0], s[1]), s[2])).collect();
        let fp = |m: i64| if m < 0 { P61 - (-m) as u64 } else { m as u64 };
        assert_eq!(got, want.iter().map(|&m| fp(m)).collect::<Vec<_>>());
        // Wrong parameters: the window edges do not survive a Delta = 2^20 rounding of a 2^21-scaled ciphertext.
        let j20 = JointRoundParams::pt6();
        let wrong = ct.distributed_decrypt_6planes_3pc_with(&ctx, &keys, &settled, &w, &seeds, &j20).expect("own token");
        let got20: Vec<u64> = wrong.iter().map(|s| add_p61(add_p61(s[0], s[1]), s[2])).collect();
        assert_ne!(got20, got);
    }

    /// The Lean counterexample (`tooth_pt6_3c_k689_counterexample`): at `K = 689` and `e = -3 * 127 * 689` the
    /// integer `floor((Delta m + e + offset) / Delta) - bias` itself is `m - 1`.
    #[test]
    fn tooth_k689_counterexample_matches_lean() {
        let jr = JointRoundParams::pt6();
        let x = (jr.delta() as i128) * (jr.m_bias as i128) + (jr.delta() / 4) as i128 - (3 * 127 * 689) as i128;
        assert!(x.rem_euclid(jr.delta() as i128) >= (jr.delta() / 2) as i128);
        assert_eq!(x.div_euclid(jr.delta() as i128) - jr.m_bias as i128, -1);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn digest_u64s(vals: &[u64]) -> String {
        let mut h = Ts::new(ds::LEAF);
        for v in vals {
            h.absorb(&v.to_le_bytes());
        }
        h.digest().iter().map(|b| format!("{b:02x}")).collect()
    }

    fn log2_binom(n: u64, k: u64) -> f64 {
        (0..k).map(|i| ((n - i) as f64).log2() - ((i + 1) as f64).log2()).sum()
    }

    /// Tooth: on every encryption path a key one encryption below its cap is served and charged, and the next
    /// encryption is refused with the exact [`SampleCapExceeded`], charges nothing and issues no batch. Before
    /// the caps every one was served. Covers the single-key path at [`PT6_SINGLE_KEY_ROW_CAP`], the joint path at
    /// [`PT6_JOINT_KEY_ROW_CAP`], and a custodian's share used as a single key, which is charged on its own
    /// counter at the single-key cap and so cannot exceed it by going around the joint counter.
    #[test]
    fn pt6_encryptions_stop_at_the_key_row_cap() {
        let ctx = SubringPt6Ctx::new();
        // fresh secrets: the counters live in the per-secret ledger and this test writes them
        let seeds = SeedSource::OsEntropy;
        let (b_tok, k) = (3usize, 4usize);
        let req = (b_tok * k) as u64;
        let refused = |cap| SampleCapExceeded { requested_rows: req, rows_used: cap, cap };

        let keys = keygen_pt6_3custodian(&ctx, &seeds);
        let shares = vec![[1i64, -2, 3]; b_tok * k];
        SeededPt6ActCt::encrypt_3custodian_shares(&ctx, &keys, &shares, b_tok, k, &seeds).unwrap();
        assert_eq!(keys.rows_used(), req);
        keys.rows_used.store(PT6_JOINT_KEY_ROW_CAP - req, Ordering::SeqCst);
        SeededPt6ActCt::encrypt_3custodian_shares(&ctx, &keys, &shares, b_tok, k, &seeds).unwrap();
        let issued = keys.batches_issued();
        let err = SeededPt6ActCt::encrypt_3custodian_shares(&ctx, &keys, &shares, b_tok, k, &seeds).err().unwrap();
        assert_eq!(err, refused(PT6_JOINT_KEY_ROW_CAP));
        assert_eq!((keys.rows_used(), keys.batches_issued()), (PT6_JOINT_KEY_ROW_CAP, issued));

        let msg = vec![5i8; b_tok * k];
        for sk in [&keygen_pt6(&ctx, &seeds), &keys.shares[1]] {
            SeededPt6ActCt::encrypt(&ctx, sk, &msg, b_tok, k, &seeds).unwrap();
            assert_eq!(sk.rows_used(), req);
            sk.rows_used.store(PT6_SINGLE_KEY_ROW_CAP - req, Ordering::SeqCst);
            SeededPt6ActCt::encrypt(&ctx, sk, &msg, b_tok, k, &seeds).unwrap();
            let issued = sk.batches_issued();
            assert_eq!(SeededPt6ActCt::encrypt(&ctx, sk, &msg, b_tok, k, &seeds).err().unwrap(), refused(PT6_SINGLE_KEY_ROW_CAP));
            assert_eq!((sk.rows_used(), sk.batches_issued()), (PT6_SINGLE_KEY_ROW_CAP, issued));
        }
        assert_eq!(keys.rows_used(), PT6_JOINT_KEY_ROW_CAP);
    }

    /// The Tier-1 rows of `validation/results/concrete_lattice_security.json` price the distributions these samplers
    /// draw: every share coefficient and per-party noise is uniform ternary (each value within 4.5 standard errors
    /// of `1/3` over 3 x 2304 coefficients and 3 x 2304 noises), each view's secret pmf is the share-sum of that,
    /// and the one-corrupt row clears [`PT6_ONE_CORRUPT_MIN_BITS`]. Sparse shares (`P(+-1) = 1/9`) or noises
    /// (`P(+-1) = 1/8`) fail the frequency check; the estimate of the earlier sparse rows (`2^128.1`) fails the floor.
    #[test]
    fn tier1_samplers_match_the_priced_rows_and_one_corrupt_clears_the_floor() {
        let ctx = SubringPt6Ctx::new();
        let mut counts = [0usize; 3];
        let n = 3 * RING_N_PT;
        for p in 0..3 {
            let mut h = Ts::new(ds::KEYGEN);
            h.absorb(&[p as u8 + 7; 32]).absorb(b"pt6_3pc_sk_u3").absorb_u32(p as u32);
            let mut st = h.reader();
            let s: Vec<i8> = (0..RING_N_PT).map(|_| pt6_ternary(&mut st)).collect();
            // the keygen draws exactly this vector
            assert_eq!(keygen_pt6_share(&ctx, p, &[p as u8 + 7; 32]).s_eval, ctx.eval_ternary(&s));
            for v in s {
                counts[(v + 1) as usize] += 1;
            }
        }
        let keys = keygen_pt6_3custodian(&ctx, &SeedSource::OsEntropy);
        let (b_tok, k) = (RING_N_PT, 3usize);
        let zeros = vec![[0i64; 3]; b_tok * k];
        let ct = SeededPt6ActCt::encrypt_3custodian_shares(&ctx, &keys, &zeros, b_tok, k, &SeedSource::OsEntropy).unwrap();
        // b = sum_p (e_p - <a, s_p>) on a zero message, so b + sum_p <a, s_p> is the noise sum
        let mut sums = [0usize; 7];
        for col in 0..k {
            let a_col = expand_a_col(&ct.seed_a, ct.batch, col);
            let sa: Vec<Vec<u64>> = (0..3).map(|p| ctx.mul_mod_qpt6(&keys.shares[p].s_eval, &a_col)).collect();
            for row in 0..b_tok {
                let mut e = ct.b_body[row * k + col] as i128;
                for p in 0..3 {
                    e += sa[p][row] as i128;
                }
                let e = e.rem_euclid(Q_PT6 as i128);
                let e = if e > (Q_PT6 / 2) as i128 { e - Q_PT6 as i128 } else { e };
                assert!((-3..=3).contains(&e), "noise sum {e} outside [-3, 3]");
                sums[(e + 3) as usize] += 1;
            }
        }
        // the sum of three uniform ternary draws: P(0) = 7/27; three quarter-ternary draws give P(0) = 27/64
        let p0 = sums[3] as f64 / (b_tok * k) as f64;
        let se0 = (7.0 / 27.0 * 20.0 / 27.0 / (b_tok * k) as f64).sqrt();
        assert!((p0 - 7.0 / 27.0).abs() < 4.5 * se0, "noise-sum P(0) = {p0}, uniform ternary gives 7/27");
        let se = (1.0 / 3.0 * 2.0 / 3.0 / n as f64).sqrt();
        for (v, &c) in counts.iter().enumerate() {
            let f = c as f64 / n as f64;
            assert!((f - 1.0 / 3.0).abs() < 4.5 * se, "share coefficient {} has frequency {f}", v as i64 - 1);
        }

        let json: serde_json::Value =
            serde_json::from_str(include_str!("../../../validation/results/concrete_lattice_security.json")).unwrap();
        let row = |view: &str| {
            json["parameter_sets"].as_array().unwrap().iter().find(|r| r["name"] == format!("darkpouw_tier1_pt6_n2304_{view}")).unwrap().clone()
        };
        for (view, honest) in [("joint", 3i64), ("one_corrupt", 2), ("two_corrupt", 1)] {
            let r = row(view);
            assert_eq!(r["n"].as_u64(), Some(RING_N_PT as u64));
            assert_eq!(r["q"].as_u64(), Some(Q_PT6));
            let pmf = r["secret"]["pmf"].as_object().unwrap();
            // share-sum of `honest` uniform ternary coefficients: P(0) of the sum by direct count
            let mut dist = vec![1.0f64];
            for _ in 0..honest {
                let mut nx = vec![0.0; dist.len() + 2];
                for (i, &pi) in dist.iter().enumerate() {
                    for j in 0..3 {
                        nx[i + j] += pi / 3.0;
                    }
                }
                dist = nx;
            }
            for (i, &pi) in dist.iter().enumerate() {
                let v = i as i64 - honest;
                let got = pmf[&v.to_string()].as_f64().unwrap();
                assert!((got - pi).abs() < 1e-12, "{view}: priced P({v}) = {got}, sampler gives {pi}");
            }
            assert!((r["error"]["var"].as_f64().unwrap() - honest as f64 * 2.0 / 3.0).abs() < 1e-12, "{view}: priced noise variance");
            assert_eq!(r["arora_ge"]["sample_cap"].as_u64(), Some(PT6_JOINT_KEY_ROW_CAP));
        }
        let bits = row("one_corrupt")["summary"]["classical_bits"].as_f64().unwrap();
        assert!(bits >= PT6_ONE_CORRUPT_MIN_BITS, "one-corrupt estimate 2^{bits} below the 2^{PT6_ONE_CORRUPT_MIN_BITS} floor");
    }

    /// Tooth: a key re-derived from the same seed holds the same secret and the same counter, so a copy
    /// filled to the cap refuses the other copy too, single key, share and joint key alike. Before the
    /// ledger every keygen call returned a zero counter and the second copy was served.
    #[test]
    fn pt6_rederived_keys_share_the_row_counter() {
        let ctx = SubringPt6Ctx::new();
        let (b_tok, k) = (2usize, 3usize);
        let req = (b_tok * k) as u64;
        let msg = vec![1i8; b_tok * k];
        let enc = SeedSource::OsEntropy;

        let own = [0x5au8; 32];
        let (a, b) = (keygen_pt6_share(&ctx, 2, &own), keygen_pt6_share(&ctx, 2, &own));
        assert_eq!(a.s_eval(), b.s_eval());
        a.rows_used.store(PT6_SINGLE_KEY_ROW_CAP - req, Ordering::SeqCst);
        SeededPt6ActCt::encrypt(&ctx, &a, &msg, b_tok, k, &enc).unwrap();
        assert!(SeededPt6ActCt::encrypt(&ctx, &b, &msg, b_tok, k, &enc).is_err());
        assert_eq!((a.rows_used(), b.rows_used()), (PT6_SINGLE_KEY_ROW_CAP, PT6_SINGLE_KEY_ROW_CAP));

        let seed = SeedSource::FixedForBenchmark(b"pt6-rederive-single");
        let (c, d) = (keygen_pt6(&ctx, &seed), keygen_pt6(&ctx, &seed));
        c.rows_used.store(PT6_SINGLE_KEY_ROW_CAP, Ordering::SeqCst);
        assert!(SeededPt6ActCt::encrypt(&ctx, &d, &msg, b_tok, k, &enc).is_err());

        let seed = SeedSource::FixedForBenchmark(b"pt6-rederive-joint");
        let (j1, j2) = (keygen_pt6_3custodian(&ctx, &seed), keygen_pt6_3custodian(&ctx, &seed));
        j1.rows_used.store(PT6_JOINT_KEY_ROW_CAP, Ordering::SeqCst);
        let shares = vec![[1i64, 0, -1]; b_tok * k];
        assert!(SeededPt6ActCt::encrypt_3custodian_shares(&ctx, &j2, &shares, b_tok, k, &enc).is_err());
        // a different secret has its own counter
        let other = keygen_pt6_3custodian(&ctx, &SeedSource::FixedForBenchmark(b"pt6-rederive-other"));
        assert_eq!(other.rows_used(), 0);
    }

    /// Each cap against the algebraic attack on the noise its path draws (`D = 3` single key, `D = 5` joint
    /// key against one corrupt custodian): below the linearisation count, and XL at the cap first has enough
    /// equations at exactly the stated degree with the stated monomial count. A cap one step looser (`x 2^7`
    /// single, `x 2^9` joint) is past the linearisation count or loses the stated margin.
    #[test]
    fn pt6_caps_are_below_the_arora_ge_and_xl_thresholds() {
        let n = RING_N_PT as u64;
        let xl = |cap: u64, deg: u64| {
            let lc = (cap as f64).log2();
            let d = (deg..).find(|&d| lc + log2_binom(n + d - deg, d - deg) >= log2_binom(n + d, d)).unwrap();
            (d, log2_binom(n + d, d))
        };
        assert!(log2_binom(n + 3, 3) > (PT6_SINGLE_KEY_ROW_CAP as f64).log2() + 6.0);
        let (d, m) = xl(PT6_SINGLE_KEY_ROW_CAP, 3);
        assert_eq!(d, 11);
        assert!((m - 97.7).abs() < 0.1 && 2.0 * m > 128.0);
        assert!(log2_binom(n + 3, 3) < ((PT6_SINGLE_KEY_ROW_CAP << 7) as f64).log2());

        assert!(log2_binom(n + 5, 5) > (PT6_JOINT_KEY_ROW_CAP as f64).log2() + 8.0);
        let (d, m) = xl(PT6_JOINT_KEY_ROW_CAP, 5);
        assert_eq!(d, 12);
        assert!((m - 105.25).abs() < 0.1 && 2.0 * m > 128.0);
        assert!(log2_binom(n + 5, 5) < ((PT6_JOINT_KEY_ROW_CAP << 9) as f64).log2());
    }

    /// Fixed-seed key evaluations, one ring product over edge and uniform inputs, and a 3-custodian
    /// encryption, pinned byte for byte.
    #[test]
    fn ring_eval_product_and_encrypt_bytes_pinned() {
        let ctx = SubringPt6Ctx::new();
        let seeds = SeedSource::FixedForBenchmark(b"pt6-byte-pin");
        let keys = keygen_pt6_3custodian(&ctx, &seeds);
        let s_eval: Vec<u64> = keys.shares.iter().flat_map(|s| s.s_eval.iter().copied()).collect();
        let mut st = {
            let mut h = Ts::new(ds::SEED);
            h.absorb(b"pt6-byte-pin/x");
            h.reader()
        };
        let half = Q_PT6 / 2;
        let mut x: Vec<u64> = (0..RING_N_PT).map(|_| st.next_below(Q_PT6)).collect();
        for (i, v) in [0, 1, half - 1, half, half + 1, Q_PT6 - 1].into_iter().enumerate() {
            x[i * 97] = v;
        }
        let prod = ctx.mul_mod_qpt6(&keys.shares[1].s_eval, &x);
        let (b_tok, k) = (5usize, 16usize);
        let m_shares: Vec<[i64; 3]> = (0..b_tok * k)
            .map(|i| {
                let (a, b) = ((st.next_u64() >> 21) as i64 - (1 << 42), (st.next_u64() >> 21) as i64 - (1 << 42));
                [a, b, (i as i64 % 255) - 127 - a - b]
            })
            .collect();
        let ct = SeededPt6ActCt::encrypt_3custodian_shares(&ctx, &keys, &m_shares, b_tok, k, &seeds).unwrap();
        let got = [digest_u64s(&s_eval), digest_u64s(&prod), digest_u64s(&ct.b_body)];
        let want = [
            "5c8e14447115250a57bf5ae10ee2ff82ab63c8a03a6a1c7622cac405191d1473",
            "0c3586d382f82c7bf57164b781425621ee0a3ee3883bfd90aaf86637b41dacc3",
            "5d3c290e5dae206ca8e768b5f9471b34bf749959eeb6641d94f8e2db12a5980d",
        ];
        // one assertion over all three, so a change shows every new digest at once
        assert_eq!(got.each_ref().map(|g| g.as_str()), want, "[key evaluations, ring product, ciphertext] bytes changed");
    }
}
