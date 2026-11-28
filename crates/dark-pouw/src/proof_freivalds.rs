// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Succinct winning sub-tile proofs (`B61Ext5` sumcheck + `TurboSHAKE256` strip Merkle openings,
//! `< 20 KiB` up to `r = 512`, `< 1 ms` verify) and public ciphertext Freivalds settlement
//! (`O(n^2)` lazy-64 `B61Ext5` check on final `C mod p61`, `0` secret-key / `IND-CPA-D` calls).

use crate::field::Prime;
use crate::par::par_map;
use crate::pouw::*;
use crate::xof::{ds, merkle_verify, Digest, Ts};
use hfhss_benches::{
    add_p61, eval_mle_ext5, prove_sumcheck_ext5, reduce_p61_u128, verify_sumcheck_ext5, B61Ext5,
    SumcheckProofExt5, P61,
};

#[derive(Clone)]
pub struct WinningTileProof {
    pub t: u16,
    pub i: u16,
    pub l: u16,
    pub j: u16,
    pub su: u8,
    pub sv: u8,
    pub m_sub: [u8; 256],       // 16 x 16 winning sub-tile in [0, p_t)
    pub q_sub: Vec<u32>,        // 256 exact integer quotients `<= r * (p_t - 1)`
    pub a_strip: Vec<u8>,       // 16 x r strip of A^{(t)}
    pub b_strip: Vec<u8>,       // r x 16 strip of B^{(t)}
    pub a_path: Vec<Digest>,
    pub b_path: Vec<Digest>,
    pub sumcheck: SumcheckProofExt5,
}

impl std::fmt::Debug for WinningTileProof {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("WinningTileProof")
            .field("coords", &(self.t, self.i, self.l, self.j, self.su, self.sv))
            .field("sumcheck_rounds", &self.sumcheck.round_evals.len())
            .finish()
    }
}

impl PartialEq for WinningTileProof {
    fn eq(&self, o: &Self) -> bool {
        (self.t, self.i, self.l, self.j, self.su, self.sv) == (o.t, o.i, o.l, o.j, o.su, o.sv)
            && self.m_sub == o.m_sub
            && self.q_sub == o.q_sub
            && self.a_strip == o.a_strip
            && self.b_strip == o.b_strip
            && self.a_path == o.a_path
            && self.b_path == o.b_path
            && self.sumcheck.claimed_sum == o.sumcheck.claimed_sum
            && self.sumcheck.round_evals == o.sumcheck.round_evals
            && self.sumcheck.final_f == o.sumcheck.final_f
            && self.sumcheck.final_g == o.sumcheck.final_g
    }
}
impl Eq for WinningTileProof {}

fn sample_ext5_vec(st: &mut crate::xof::FieldStream, len: usize) -> Vec<B61Ext5> {
    (0..len).map(|_| B61Ext5(std::array::from_fn(|_| st.next_below(P61)))).collect()
}

fn fs_sumcheck_coins(
    h: &Header, t: u16, i: u16, l: u16, j: u16, su: u8, sv: u8, m_sub: &[u8; 256], q_sub: &[u32], rounds: usize,
) -> (Vec<B61Ext5>, Vec<B61Ext5>, Vec<B61Ext5>) {
    let mut x = Ts::new(ds::SUMCHECK);
    x.absorb(&h.sigma).absorb_u64(h.eta).absorb(&h.root);
    for v in [t, i, l, j] {
        x.absorb(&v.to_le_bytes());
    }
    x.absorb(&[su, sv]).absorb(m_sub);
    for &q in q_sub {
        x.absorb_u32(q);
    }
    let mut rd = x.reader();
    (sample_ext5_vec(&mut rd, SUB_R), sample_ext5_vec(&mut rd, SUB_R), sample_ext5_vec(&mut rd, rounds))
}

fn build_noised_strips(
    h: &Header, t: usize, i: usize, l: usize, j: usize, su: usize, sv: usize, r: usize, f: &Prime,
    a_strip: &[u8], b_strip: &[u8],
) -> (Vec<u32>, Vec<u32>) {
    let el_full = noise_block(h, t, Kind::EL, i, f, r);
    let er_blk = noise_block(h, t, Kind::ER, l, f, r);
    let fl_blk = noise_block(h, t, Kind::FL, l, f, r);
    let fr_full = noise_block(h, t, Kind::FR, j, f, r);

    let mut a1_strip = vec![0u32; SUB_R * r];
    for u in 0..SUB_R {
        let el_row = &el_full[(su * SUB_R + u) * r..(su * SUB_R + u + 1) * r];
        for k in 0..r {
            let mut acc = 0u32;
            for z in 0..r {
                acc += el_row[z] * er_blk[z * r + k];
            }
            a1_strip[u * r + k] = f.add(a_strip[u * r + k] as u32, f.red(acc));
        }
    }
    let mut b1_strip = vec![0u32; r * SUB_R];
    for k in 0..r {
        let fl_row = &fl_blk[k * r..(k + 1) * r];
        for v in 0..SUB_R {
            let col = sv * SUB_R + v;
            let mut acc = 0u32;
            for z in 0..r {
                acc += fl_row[z] * fr_full[z * r + col];
            }
            b1_strip[k * SUB_R + v] = f.add(b_strip[k * SUB_R + v] as u32, f.red(acc));
        }
    }
    (a1_strip, b1_strip)
}

pub fn prove_winning_tile(
    job: &Job, h: &Header, t: usize, i: usize, l: usize, j: usize, su: usize, sv: usize,
) -> WinningTileProof {
    let (d, f) = (job.dims, job.primes[t]);
    let r = d.r;
    assert!(r.is_power_of_two(), "tile size r must be a power of two for multilinear sumcheck");
    let a_strip = extract_a_strip(&job.a[t], d.k, i, l, su, r);
    let b_strip = extract_b_strip(&job.b[t], d.n, l, j, sv, r);
    let (a1, b1) = build_noised_strips(h, t, i, l, j, su, sv, r, &f, &a_strip, &b_strip);

    let mut m_sub = [0u8; 256];
    let mut q_sub = vec![0u32; 256];
    for u in 0..SUB_R {
        for v in 0..SUB_R {
            let mut sum = 0u32;
            for k in 0..r {
                sum += a1[u * r + k] * b1[k * SUB_R + v];
            }
            q_sub[u * SUB_R + v] = sum / f.p;
            m_sub[u * SUB_R + v] = (sum % f.p) as u8;
        }
    }
    let rounds = r.trailing_zeros() as usize;
    let (alpha, beta, chals) =
        fs_sumcheck_coins(h, t as u16, i as u16, l as u16, j as u16, su as u8, sv as u8, &m_sub, &q_sub, rounds);
    let f_vec: Vec<B61Ext5> = (0..r)
        .map(|k| (0..SUB_R).fold(B61Ext5::ZERO, |acc, u| acc.add(alpha[u].scale_base(a1[u * r + k] as u64))))
        .collect();
    let g_vec: Vec<B61Ext5> = (0..r)
        .map(|k| (0..SUB_R).fold(B61Ext5::ZERO, |acc, v| acc.add(beta[v].scale_base(b1[k * SUB_R + v] as u64))))
        .collect();
    let sumcheck = prove_sumcheck_ext5(&f_vec, &g_vec, &chals);

    WinningTileProof {
        t: t as u16,
        i: i as u16,
        l: l as u16,
        j: j as u16,
        su: su as u8,
        sv: sv as u8,
        m_sub,
        q_sub,
        a_strip,
        b_strip,
        a_path: job.tree.path(job.leaf_idx_a(t, i, l, su)),
        b_path: job.tree.path(job.leaf_idx_b(t, l, j, sv)),
        sumcheck,
    }
}

pub fn verify_winning_tile(
    h: &Header, d: &Dims, primes: &[Prime], pf: &WinningTileProof, dm: DigestMode, target: u64,
) -> bool {
    let r = d.r;
    if !r.is_power_of_two() || r < SUB_R || r % SUB_R != 0 {
        return false;
    }
    let (t, i, l, j, su, sv) = (pf.t as usize, pf.i as usize, pf.l as usize, pf.j as usize, pf.su as usize, pf.sv as usize);
    let subs = r / SUB_R;
    if t >= primes.len() || i >= d.m / r || l >= d.k / r || j >= d.n / r || su >= subs || sv >= subs {
        return false;
    }
    if pf.a_strip.len() != SUB_R * r || pf.b_strip.len() != r * SUB_R || pf.q_sub.len() != 256 {
        return false;
    }
    let f = primes[t];
    let max_q = (r as u32) * (f.p - 1);
    if pf.m_sub.iter().chain(&pf.a_strip).chain(&pf.b_strip).any(|&b| (b as u32) >= f.p)
        || pf.q_sub.iter().any(|&q| q > max_q)
    {
        return false;
    }
    if single_ticket(h, t, i, l, j, su, sv, &pf.m_sub, dm) >= target {
        return false;
    }
    let idx_a = t * d.strips_a_per_plane() + (i * (d.k / r) + l) * subs + su;
    let idx_b = primes.len() * d.strips_a_per_plane() + t * d.strips_b_per_plane() + (l * (d.n / r) + j) * subs + sv;
    if !merkle_verify(&h.root, strip_leaf_hash(b'A', t, i, l, su, &pf.a_strip), idx_a, &pf.a_path)
        || !merkle_verify(&h.root, strip_leaf_hash(b'B', t, l, j, sv, &pf.b_strip), idx_b, &pf.b_path)
    {
        return false;
    }
    let (a1, b1) = build_noised_strips(h, t, i, l, j, su, sv, r, &f, &pf.a_strip, &pf.b_strip);
    let rounds = r.trailing_zeros() as usize;
    let (alpha, beta, chals) = fs_sumcheck_coins(h, pf.t, pf.i, pf.l, pf.j, pf.su, pf.sv, &pf.m_sub, &pf.q_sub, rounds);

    let mut expected_sum = B61Ext5::ZERO;
    for u in 0..SUB_R {
        let mut row_acc = B61Ext5::ZERO;
        for v in 0..SUB_R {
            let w_uv = (pf.q_sub[u * SUB_R + v] as u64) * (f.p as u64) + (pf.m_sub[u * SUB_R + v] as u64);
            row_acc = row_acc.add(beta[v].scale_base(w_uv));
        }
        expected_sum = expected_sum.add(alpha[u].mul(row_acc));
    }
    let f_vec: Vec<B61Ext5> = (0..r)
        .map(|k| (0..SUB_R).fold(B61Ext5::ZERO, |acc, u| acc.add(alpha[u].scale_base(a1[u * r + k] as u64))))
        .collect();
    let g_vec: Vec<B61Ext5> = (0..r)
        .map(|k| (0..SUB_R).fold(B61Ext5::ZERO, |acc, v| acc.add(beta[v].scale_base(b1[k * SUB_R + v] as u64))))
        .collect();
    let want_fg = (eval_mle_ext5(&f_vec, &chals), eval_mle_ext5(&g_vec, &chals));
    verify_sumcheck_ext5(&pf.sumcheck, expected_sum, &chals, Some(want_fg))
}

fn matvec_p61_ext5(mat: &[u64], rows: usize, cols: usize, v: &[B61Ext5]) -> Vec<B61Ext5> {
    assert_eq!(mat.len(), rows * cols);
    assert_eq!(v.len(), cols);
    par_map(rows, |i| {
        let row = &mat[i * cols..(i + 1) * cols];
        let mut total = [0u64; 5];
        for (rchunk, vchunk) in row.chunks(64).zip(v.chunks(64)) {
            let mut acc = [0u128; 5];
            for (&s, vx) in rchunk.iter().zip(vchunk) {
                let su = s as u128;
                for l in 0..5 {
                    acc[l] += su * (vx.0[l] as u128);
                }
            }
            for l in 0..5 {
                total[l] = add_p61(total[l], reduce_p61_u128(acc[l]));
            }
        }
        B61Ext5(total)
    })
}

/// Public key-free ciphertext Freivalds check on the final Garner-reconstructed `C_q = A_q * B_q mod p61`
/// over `B61Ext5` (`|B61Ext5| = p61^5 > 2^304`, soundness error `<= 1 / p61^5 < 2^-304`, `0` secret-key calls!).
pub fn freivalds_mod_p61_ext5(
    a_q: &[u64], b_q: &[u64], c_q: &[u64], m: usize, k: usize, n: usize, context_bind: &Digest,
) -> bool {
    if a_q.len() != m * k || b_q.len() != k * n || c_q.len() != m * n || c_q.iter().any(|&x| x >= P61) {
        return false;
    }
    let mut h = Ts::new(ds::FREIVALDS);
    h.absorb(context_bind).absorb_u32(m as u32).absorb_u32(k as u32).absorb_u32(n as u32);
    let mut raw_buf = [0u8; 4096];
    for chunk in c_q.chunks(512) {
        for (idx, &x) in chunk.iter().enumerate() {
            raw_buf[8 * idx..8 * (idx + 1)].copy_from_slice(&x.to_le_bytes());
        }
        h.absorb(&raw_buf[..8 * chunk.len()]);
    }
    let v = sample_ext5_vec(&mut h.reader(), n);
    let bv = matvec_p61_ext5(b_q, k, n, &v);
    let mut abv = Vec::with_capacity(m);
    for i in 0..m {
        let row = &a_q[i * k..(i + 1) * k];
        let mut tot = B61Ext5::ZERO;
        for (&s, bvx) in row.iter().zip(&bv) {
            tot = tot.add(bvx.scale_base(s));
        }
        abv.push(tot);
    }
    let cv = matvec_p61_ext5(c_q, m, n, &v);
    abv == cv
}
