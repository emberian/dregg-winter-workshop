// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Gaussian-period `C_127^(7)[Y]/(Y^256+1)` (`N_sec = 4608`, `Q = p61`) RLWE matrix encryption
//! with **32-byte PRG-seeded `a`-masks** and KeyGen L1-norm filtering for rectangular LLM shapes.
//! Every encryption draws `seed_a` and `seed_e` from a `SeedSource` and takes a fresh per-key batch index.

use crate::par::par_map;
use crate::proof_freivalds::{residue_operand_digest, weight_digest_i8, Settled, SettledRelation, SettlementMismatch};
use crate::xof::{ds, BatchCounter, Digest, FieldStream, SeedSource, Ts};
use hfhss_benches::{add_p61, reduce_p61_u128, sub_p61, NegacyclicNtt, C127_DEG, C127_OMEGA_P61, P61};

pub const NY: usize = 256;
pub const DEG_W: usize = C127_DEG;
pub const RING_N: usize = DEG_W * NY; // 4,608; gcd(512, 127) = 1 (zero cyclotomic splitting!)
pub const Q: u64 = P61;
pub const KEYGEN_MAX_L1: usize = 3350; // Rejects > 5-sigma ternary L1 tail (`E[||s||_1] = 3072`)

fn powmod(mut b: u64, mut e: u64) -> u64 {
    let mut acc = 1u64;
    b %= Q;
    while e > 0 {
        if e & 1 == 1 {
            acc = ((acc as u128 * b as u128) % (Q as u128)) as u64;
        }
        b = ((b as u128 * b as u128) % (Q as u128)) as u64;
        e >>= 1;
    }
    acc
}

pub struct RingCtx {
    pub fwd: [[u64; DEG_W]; DEG_W],
    pub inv: [[u64; DEG_W]; DEG_W],
    pub ntt: NegacyclicNtt,
}

#[derive(Clone)]
pub struct EvalElem(pub Vec<u64>);

impl Default for RingCtx {
    fn default() -> Self {
        Self::new()
    }
}

impl RingCtx {
    pub fn new() -> Self {
        let mut fwd = [[0u64; DEG_W]; DEG_W];
        for (l, row) in fwd.iter_mut().enumerate() {
            for (w, x) in row.iter_mut().enumerate() {
                *x = C127_OMEGA_P61[(l + w) % DEG_W];
            }
        }
        let mut a = fwd;
        let mut inv = [[0u64; DEG_W]; DEG_W];
        for (i, row) in inv.iter_mut().enumerate() {
            row[i] = 1;
        }
        let mulm = |x: u64, y: u64| ((x as u128 * y as u128) % (Q as u128)) as u64;
        for col in 0..DEG_W {
            let piv = (col..DEG_W).find(|&r| a[r][col] != 0).expect("C127 slot matrix invertible");
            a.swap(piv, col);
            inv.swap(piv, col);
            let pinv = powmod(a[col][col], Q - 2);
            for k in 0..DEG_W {
                a[col][k] = mulm(a[col][k], pinv);
                inv[col][k] = mulm(inv[col][k], pinv);
            }
            for r in 0..DEG_W {
                if r != col && a[r][col] != 0 {
                    let f = a[r][col];
                    for k in 0..DEG_W {
                        a[r][k] = (a[r][k] + Q - mulm(f, a[col][k])) % Q;
                        inv[r][k] = (inv[r][k] + Q - mulm(f, inv[col][k])) % Q;
                    }
                }
            }
        }
        Self { fwd, inv, ntt: NegacyclicNtt::new(NY, Q) }
    }

    pub fn eval(&self, x: &[u64]) -> EvalElem {
        assert_eq!(x.len(), RING_N);
        let mut out = vec![0u64; RING_N];
        for y in 0..NY {
            for l in 0..DEG_W {
                let mut acc = 0u128;
                for w in 0..DEG_W {
                    acc += (self.fwd[l][w] as u128) * (x[w * NY + y] as u128);
                }
                out[l * NY + y] = self.ntt.ctx.to_mont(reduce_p61_u128(acc));
            }
        }
        for l in 0..DEG_W {
            self.ntt.forward(&mut out[l * NY..(l + 1) * NY]);
        }
        EvalElem(out)
    }

    pub fn mul(&self, s: &EvalElem, x: &[u64]) -> Vec<u64> {
        let mut e = self.eval(x).0;
        for (v, &sv) in e.iter_mut().zip(&s.0) {
            *v = self.ntt.ctx.mul(*v, sv);
        }
        for l in 0..DEG_W {
            self.ntt.inverse(&mut e[l * NY..(l + 1) * NY]);
        }
        for v in &mut e {
            *v = self.ntt.ctx.from_mont(*v);
        }
        let mut out = vec![0u64; RING_N];
        for y in 0..NY {
            for w in 0..DEG_W {
                let mut acc = 0u128;
                for l in 0..DEG_W {
                    acc += (self.inv[w][l] as u128) * (e[l * NY + y] as u128);
                }
                out[w * NY + y] = reduce_p61_u128(acc);
            }
        }
        out
    }
}

/// Maximum RLWE ciphertext entries (`b_tok * k`) a single [`SecretKey`] may ever emit (persisted via [`RowLedger`]).
pub const RLWE_SAMPLE_CAP: u64 = 1 << 24;

pub struct SecretKey {
    pub s: EvalElem,
    pub l1_norm: usize,
    pub batches: BatchCounter,
    rows_used: std::sync::Arc<crate::xof::RowLedger>,
}

impl SecretKey {
    pub fn rows_used(&self) -> u64 {
        self.rows_used.used()
    }

    pub fn is_durable(&self) -> bool {
        self.rows_used.is_durable()
    }
}

pub fn keygen_filtered(ctx: &RingCtx, seeds: &SeedSource) -> SecretKey {
    let seed = seeds.draw(b"rlwe/keygen");
    for attempt in 0u32.. {
        let mut h = Ts::new(ds::KEYGEN);
        h.absorb(&seed).absorb(b"sk").absorb_u32(attempt);
        let mut st = h.reader();
        let mut l1 = 0usize;
        let s: Vec<u64> = (0..RING_N)
            .map(|_| match st.next_mod(3) {
                0 => {
                    l1 += 1;
                    Q - 1
                }
                1 => 0,
                _ => {
                    l1 += 1;
                    1
                }
            })
            .collect();
        if l1 <= KEYGEN_MAX_L1 {
            let mut kh = Ts::new(ds::KEYGEN);
            kh.absorb(b"ring-fhe/sk-id/v1");
            for &v in &s {
                kh.absorb_u64(v);
            }
            let rows_used = crate::xof::key_row_budget("ring-fhe", &[kh.digest()], seeds.is_fixed_for_benchmark());
            return SecretKey { s: ctx.eval(&s), l1_norm: l1, batches: BatchCounter::default(), rows_used };
        }
    }
    unreachable!()
}

fn cbd21(st: &mut FieldStream) -> u64 {
    let x = st.next_u64();
    let a = (x & 0x1f_ffff).count_ones() as i64;
    let b = ((x >> 21) & 0x1f_ffff).count_ones() as i64;
    (a - b).rem_euclid(Q as i64) as u64
}

/// WAN-compact RLWE activation ciphertext for rectangular `B_tok x K` batch (`B_tok <= 4608`):
/// transmits ONLY a 32-byte PRG seed `seed_a`, the 8-byte batch index and `b_body` (`B_tok x K`),
/// omitting the `4608 x K` `a`-matrix!
#[derive(Clone)]
pub struct SeededActCt {
    pub b_tok: usize,
    pub k: usize,
    pub delta: u64,
    pub seed_a: Digest,
    pub batch: u64,
    pub b_body: Vec<u64>, // row-major B_tok x K
}

fn expand_a_col(seed_a: &Digest, batch: u64, col: usize) -> Vec<u64> {
    let mut ha = Ts::new(ds::KEYGEN);
    ha.absorb(seed_a).absorb(b"a_col").absorb_u64(batch).absorb_u32(col as u32);
    let mut sta = ha.reader();
    (0..RING_N).map(|_| sta.next_below(Q)).collect()
}

impl SeededActCt {
    pub fn wan_bytes(&self) -> usize {
        32 + 8 + 8 * self.b_body.len()
    }
    pub fn unseeded_wan_bytes(&self) -> usize {
        8 * (self.b_tok + RING_N) * self.k
    }

    pub fn encrypt(
        ctx: &RingCtx,
        sk: &SecretKey,
        m_act: &[i64],
        b_tok: usize,
        k: usize,
        delta: u64,
        seeds: &SeedSource,
    ) -> Self {
        Self::try_encrypt(ctx, sk, m_act, b_tok, k, delta, seeds).expect("ring_fhe sample cap exceeded")
    }

    pub fn try_encrypt(
        ctx: &RingCtx,
        sk: &SecretKey,
        m_act: &[i64],
        b_tok: usize,
        k: usize,
        delta: u64,
        seeds: &SeedSource,
    ) -> Result<Self, crate::compact_mlwe::SampleCapExceeded> {
        assert!(b_tok <= RING_N && m_act.len() == b_tok * k);
        let req = (b_tok * k) as u64;
        sk.rows_used.charge(req, RLWE_SAMPLE_CAP).map_err(|rows_used| crate::compact_mlwe::SampleCapExceeded {
            requested_rows: req,
            rows_used,
            cap: RLWE_SAMPLE_CAP,
        })?;
        let (seed_a, seed_e, batch) = (seeds.draw(b"rlwe/seed_a"), seeds.draw(b"rlwe/seed_e"), sk.batches.next());
        let cols = par_map(k, |col| {
            let sa = ctx.mul(&sk.s, &expand_a_col(&seed_a, batch, col));
            let mut he = Ts::new(ds::NOISE);
            he.absorb(&seed_e).absorb(b"rlwe_e_col").absorb(&seed_a).absorb_u64(batch).absorb_u32(col as u32);
            let mut ste = he.reader();
            (0..b_tok)
                .map(|row| {
                    let e = cbd21(&mut ste);
                    let scaled = (m_act[row * k + col] as i128 * delta as i128).rem_euclid(Q as i128) as u64;
                    sub_p61(add_p61(scaled, e), sa[row])
                })
                .collect::<Vec<u64>>()
        });
        let mut b_body = vec![0u64; b_tok * k];
        for (col, bcol) in cols.iter().enumerate() {
            for row in 0..b_tok {
                b_body[row * k + col] = bcol[row];
            }
        }
        Ok(Self { b_tok, k, delta, seed_a, batch, b_body })
    }

    /// Miner-side expansion into stacked `rows_pad x K` (`rows_pad = (B_tok + RING_N)` rounded up to `r`).
    pub fn expand_stacked(&self, pad_multiple: usize) -> (Vec<u64>, usize) {
        let rows_pad = (self.b_tok + RING_N).div_ceil(pad_multiple) * pad_multiple;
        (self.stacked_rows(rows_pad), rows_pad)
    }

    /// Stacked `[B; A_cols; 0]` with exactly `rows >= B_tok + RING_N` rows.
    pub fn stacked_rows(&self, rows: usize) -> Vec<u64> {
        assert!(rows >= self.b_tok + RING_N);
        let mut x = vec![0u64; rows * self.k];
        x[..self.b_tok * self.k].copy_from_slice(&self.b_body);
        let a_cols = par_map(self.k, |col| expand_a_col(&self.seed_a, self.batch, col));
        for (col, acol) in a_cols.iter().enumerate() {
            for l in 0..RING_N {
                x[(self.b_tok + l) * self.k + col] = acol[l];
            }
        }
        x
    }

    /// Customer decryption of a settled `C_stacked = [C_B; C_A; pad] = [B; A_cols; 0] * W mod p61` ->
    /// `(decrypted i64, max_noise)`. Decryption is modulo `p61`, so the `mod p61` settlement suffices. Refuses a
    /// token whose statement is not this ciphertext's stacked operand times `w_int8` before any key work.
    pub fn decrypt(
        &self, ctx: &RingCtx, sk: &SecretKey, settled: &Settled<Vec<u64>>, w_int8: &[i8],
    ) -> Result<(Vec<i64>, u64), SettlementMismatch> {
        let st = settled.statement();
        if st.relation != SettledRelation::GemmModP61 || st.k != self.k || st.m < self.b_tok + RING_N || w_int8.len() != self.k * st.n {
            return Err(SettlementMismatch::Shape);
        }
        if weight_digest_i8(w_int8, self.k, st.n) != st.w_digest {
            return Err(SettlementMismatch::Weight);
        }
        if residue_operand_digest(&self.stacked_rows(st.m), st.m, self.k) != st.a_digest {
            return Err(SettlementMismatch::Ciphertext);
        }
        let (n, c_stacked) = (st.n, settled.value());
        let sa_cols = par_map(n, |j| {
            let c_a: Vec<u64> = (0..RING_N).map(|l| c_stacked[(self.b_tok + l) * n + j]).collect();
            ctx.mul(&sk.s, &c_a)
        });
        let mut out = vec![0i64; self.b_tok * n];
        let mut max_err = 0u64;
        let half_q = Q / 2;
        for i in 0..self.b_tok {
            for j in 0..n {
                let phase = add_p61(c_stacked[i * n + j], sa_cols[j][i]);
                let centered: i128 = if phase > half_q { (phase as i128) - (Q as i128) } else { phase as i128 };
                let d = self.delta as i128;
                let msg = if centered >= 0 { (centered + d / 2) / d } else { (centered - d / 2) / d };
                let err = (centered - msg * d).unsigned_abs() as u64;
                max_err = max_err.max(err);
                out[i * n + j] = msg as i64;
            }
        }
        Ok((out, max_err))
    }
}
