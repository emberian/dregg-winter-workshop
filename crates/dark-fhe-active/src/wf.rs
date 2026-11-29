// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Well-formedness proof of a published key share.
//!
//! Custodian `p` publishes `P = A_key * S + E mod Q5` (`KEY_ROWS x K`) for its ternary share `S`
//! (`D_LWE5 x K`) and a ternary error `E`. The proof shows that `P` is such a sample:
//!
//! 1. Before `A_key` is known, `p` commits to `S` as one ternary column (`s_root`).
//! 2. After `A_key` is fixed, `p` commits to a second ternary column holding `E` and the balanced
//!    ternary digits `t_j` of the integer quotient `Z` (`A_c S + E = P + Q5 Z` over the integers, `A_c` the
//!    centered representative of `A_key`, `Z = sum_{j < 8} 3^j t_j`).
//! 3. With Fiat-Shamir weights `r` (rows) and `c` (columns) the entrywise residual of
//!    `A_c S + E - Q5 Z - P` over the PCS prime is combined into one inner-product claim per column. Each
//!    claim is reduced by two degree-2 sumchecks (columns, then rows) to one evaluation of the committed
//!    column, which the lattice PCS opens. The PCS opening also carries the zero-check
//!    `w (w - 1)(w + 1) = 0` on the whole column.
//!
//! What a verifier learns from an accepting proof: the committed entries are in `{-1, 0, 1}`, so
//! `|Z| <= 3280` and every entry of the residual is below `2^52` in absolute value, far below the PCS
//! prime; a residual that vanishes modulo the prime therefore vanishes over the integers, and
//! `P = A_key S + E mod Q5` with ternary `S` and `E` (`Hfhss.ActiveFhe.wf_extract_nowrap`).
//!
//! **Not hiding.** The lattice PCS is binding only. The sumcheck messages, the opened evaluations and the
//! final folded witness are functions of `S`, `E` and `Z` that this proof reveals: [`KeygenProof::leaked_field_elements`]
//! counts them. Masking them is not implemented, so this is an argument of knowledge and not a
//! zero-knowledge proof.

use crate::zq::{self, D_LWE5, Q5};
use dark_pouw::compact_mlwe::sample_noise;
use dark_pouw::par::{par_chunks_mut, par_map};
use dark_pouw::xof::Digest;
use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::poly::{eq_table, fold, interpolate_at, mle_eval};
use dsig_field::transcript::Transcript;
use dsig_lattice_pcs::commit::{AkitaCommitment, AkitaProverState};
use dsig_lattice_pcs::params::{AkitaParams, ColumnKind};
use dsig_lattice_pcs::prover::{prove_open, AkitaProof};
use dsig_lattice_pcs::ring64::fp_from_signed;
use dsig_lattice_pcs::ternary_bonsai::{commit_ternary_packed, PackedTernaryTile};
use dsig_lattice_pcs::verifier::{verify_open, AkitaVerifyError};

/// Rows of `A_key`. Each is one Matrix-LWE sample under the key and counts against the sample budget.
pub const KEY_ROWS: usize = 112;
/// Balanced ternary digits of the quotient: `|Z| <= (3^8 - 1) / 2 = 3280`.
pub const QUOT_DIGITS: usize = 8;
/// Rows of the second column: `KEY_ROWS` of `E`, then `QUOT_DIGITS * KEY_ROWS` of digits, zero padded.
pub const EZ_ROWS: usize = 1024;
const LOG_D: usize = 11;
const LOG_EZ: usize = 10;

const _: () = assert!(D_LWE5 == 1 << LOG_D && EZ_ROWS == 1 << LOG_EZ && (1 + QUOT_DIGITS) * KEY_ROWS <= EZ_ROWS);
// `|A_c S| <= D * H5`, `|E| <= 1`, `P < Q5`, `|Q5 Z| <= 3280 Q5`: the residual stays below the PCS prime.
const _: () = assert!((D_LWE5 as u128 / 2 + 1 + 3280 + 1) * (Q5 as u128) < dsig_field::fp::P as u128 / 2);

pub struct WfParams {
    pub k: usize,
    pub log_k: usize,
    pub s_params: AkitaParams,
    pub ez_params: AkitaParams,
}

impl WfParams {
    /// Parameters for key shares with `k` columns. `None` if `k` is outside the range the PCS supports.
    pub fn setup(k: usize, crs_seed: &Digest) -> Option<Self> {
        if k == 0 {
            return None;
        }
        let log_k = k.next_power_of_two().trailing_zeros() as usize;
        let mut seed2 = *crs_seed;
        seed2[0] ^= 0x5a;
        Some(Self {
            k,
            log_k,
            s_params: AkitaParams::setup_norm1(LOG_D + log_k, *crs_seed)?,
            ez_params: AkitaParams::setup_norm1(LOG_EZ + log_k, seed2)?,
        })
    }

    fn kp(&self) -> usize {
        1 << self.log_k
    }
}

/// `A_key in Z_{Q5}^{KEY_ROWS x D_LWE5}`.
pub fn expand_key_a(seed: &Digest) -> Vec<u64> {
    zq::uniform_rows(seed, b"fhe-active/a_key", &[], KEY_ROWS, D_LWE5)
}

/// Ternary error of a key share: `+-1` w.p. `1/8` each.
pub fn sample_key_error(own_seed: &Digest, owner: usize, k: usize) -> Vec<i8> {
    let mut e = vec![0i8; KEY_ROWS * k];
    par_chunks_mut(&mut e, k, |i, row| {
        let mut st = zq::stream(own_seed, b"fhe-active/key-error", &[owner as u64, i as u64]);
        for v in row {
            *v = sample_noise(&mut st) as i8;
        }
    });
    e
}

/// The key share a custodian publishes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublishedKeyShare {
    pub owner: usize,
    pub s_root: AkitaCommitment,
    pub ez_root: AkitaCommitment,
    /// `KEY_ROWS x K`, entries in `[0, Q5)`.
    pub p: Vec<u64>,
}

/// One inner-product claim `<w, a (x) c> = v` reduced to an evaluation of `w`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BilinearProof {
    /// Per column variable: the round polynomial at `0` and `2`.
    pub col_rounds: Vec<[Ext5; 2]>,
    /// `t~(theta_col)` with `t[k] = sum_row a[row] w[row, k]`.
    pub t_at: Ext5,
    pub row_rounds: Vec<[Ext5; 2]>,
    /// `w~(theta_col, theta_row)`.
    pub w_at: Ext5,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeygenProof {
    /// The claimed contribution of the `S` column; the `E`/`Z` column's is the public remainder.
    pub v_s: Ext5,
    pub sc_s: BilinearProof,
    pub sc_ez: BilinearProof,
    pub open_s: AkitaProof,
    pub open_ez: AkitaProof,
}

impl KeygenProof {
    /// Extension-field elements derived from the witness that the proof exposes outside the PCS openings.
    pub fn leaked_field_elements(&self) -> usize {
        let sc = |b: &BilinearProof| 2 * (b.col_rounds.len() + b.row_rounds.len()) + 2;
        1 + sc(&self.sc_s) + sc(&self.sc_ez)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WfError {
    Shape,
    /// A published entry is not a residue below `Q5`.
    Range,
    ColumnSumcheck,
    RowSumcheck,
    OpenS(AkitaVerifyError),
    OpenEz(AkitaVerifyError),
}

/// Prover state between the two commitment phases.
pub struct KeyCommitState {
    owner: usize,
    s_col: Vec<i8>,
    s_state: AkitaProverState,
}

impl KeyCommitState {
    pub fn s_root(&self) -> AkitaCommitment {
        self.s_state.root.clone()
    }
}

fn pad_cols<T: Copy + Default>(m: &[T], rows: usize, k: usize, rows_p: usize, kp: usize) -> Vec<T> {
    let mut out = vec![T::default(); rows_p * kp];
    for r in 0..rows {
        out[r * kp..r * kp + k].copy_from_slice(&m[r * k..(r + 1) * k]);
    }
    out
}

/// Phase 1: commit to the key share `s` (`D_LWE5 x K`, row-major, entries in `{-1, 0, 1}`).
pub fn commit_key(params: &WfParams, owner: usize, s: &[i8], blinder_seed: &Digest) -> Option<KeyCommitState> {
    if s.len() != D_LWE5 * params.k {
        return None;
    }
    let s_col = pad_cols(s, D_LWE5, params.k, D_LWE5, params.kp());
    let tile = PackedTernaryTile::from_trits_padded(1, s_col.len(), &s_col, LOG_D + params.log_k)?;
    let (s_state, _) = commit_ternary_packed(&params.s_params, &tile, *blinder_seed);
    Some(KeyCommitState { owner, s_col, s_state })
}

/// `A_c S + E` over the integers (`KEY_ROWS x K`).
fn key_share_integers(a_key: &[u64], s: &[i8], e: &[i8], k: usize) -> Vec<i64> {
    let mut out = vec![0i64; KEY_ROWS * k];
    par_chunks_mut(&mut out, k, |i, row| {
        for d in 0..D_LWE5 {
            let av = zq::center(a_key[i * D_LWE5 + d]);
            for (x, &sv) in row.iter_mut().zip(&s[d * k..(d + 1) * k]) {
                *x += av * sv as i64;
            }
        }
        for (x, &ev) in row.iter_mut().zip(&e[i * k..(i + 1) * k]) {
            *x += ev as i64;
        }
    });
    out
}

/// Integer quotients of `A_c S + E + spike * [entry == at]` by `Q5`, as a deviating prover needs them.
pub fn quotients(a_key: &[u64], s: &[i8], e: &[i8], k: usize, at: usize, spike: i64) -> Vec<i64> {
    let mut ints = key_share_integers(a_key, s, e, k);
    ints[at] += spike;
    ints.iter().map(|&v| (v - zq::from_i64(v) as i64) / Q5 as i64).collect()
}

fn balanced_digits(mut z: i64) -> [i8; QUOT_DIGITS] {
    let mut out = [0i8; QUOT_DIGITS];
    for d in out.iter_mut() {
        let r = z.rem_euclid(3);
        *d = if r == 2 { -1 } else { r as i8 };
        z = (z - *d as i64) / 3;
    }
    assert_eq!(z, 0, "quotient outside the balanced ternary range");
    out
}

struct Weights {
    /// `a_s[d] = sum_i r[i] A_c[i, d]`.
    a_s: Vec<Ext5>,
    /// Row weights of the `E`/`Z` column.
    a_ez: Vec<Ext5>,
    /// Column weights, zero beyond `K`.
    c: Vec<Ext5>,
    /// `sum_{i, k} r[i] c[k] P[i, k]`.
    rhs: Ext5,
}

fn bind_statement(tr: &mut Transcript, params: &WfParams, a_key_seed: &Digest, ks: &PublishedKeyShare) {
    tr.absorb(b"owner", &(ks.owner as u64).to_le_bytes());
    tr.absorb(b"k", &(params.k as u64).to_le_bytes());
    tr.absorb(b"a_key_seed", a_key_seed);
    tr.absorb(b"s_root", &ks.s_root.to_wire_bytes());
    tr.absorb(b"ez_root", &ks.ez_root.to_wire_bytes());
    tr.absorb(b"p", &zq::digest_u64(b"fhe-active/key-share", &[ks.owner as u64], &ks.p));
}

fn weights(tr: &mut Transcript, params: &WfParams, a_key: &[u64], p: &[u64]) -> Weights {
    let k = params.k;
    let r = tr.challenge_exts(KEY_ROWS);
    let mut c = tr.challenge_exts(k);
    c.resize(params.kp(), Ext5::ZERO);
    let a_s = par_map(D_LWE5, |d| {
        (0..KEY_ROWS).fold(Ext5::ZERO, |acc, i| acc + r[i].mul_base(fp_from_signed(zq::center(a_key[i * D_LWE5 + d]))))
    });
    let mut a_ez = vec![Ext5::ZERO; EZ_ROWS];
    let q = Fp::new(Q5);
    let mut pow3 = Fp::ONE;
    for j in 0..QUOT_DIGITS {
        let coef = Fp::ZERO - q * pow3;
        for i in 0..KEY_ROWS {
            a_ez[KEY_ROWS + j * KEY_ROWS + i] = r[i].mul_base(coef);
        }
        pow3 = pow3 * Fp::new(3);
    }
    a_ez[..KEY_ROWS].copy_from_slice(&r);
    let row_sums = par_map(KEY_ROWS, |i| (0..k).fold(Ext5::ZERO, |acc, kk| acc + c[kk].mul_base(Fp::new(p[i * k + kk]))));
    let rhs = (0..KEY_ROWS).fold(Ext5::ZERO, |acc, i| acc + r[i] * row_sums[i]);
    Weights { a_s, a_ez, c, rhs }
}

fn sumcheck_prove(tr: &mut Transcript, label: &[u8], mut f: Vec<Ext5>, mut g: Vec<Ext5>) -> (Vec<[Ext5; 2]>, Vec<Ext5>, Ext5) {
    assert_eq!(f.len(), g.len());
    let mut rounds = Vec::new();
    let mut point = Vec::new();
    while f.len() > 1 {
        let half = f.len() / 2;
        let (mut h0, mut h2) = (Ext5::ZERO, Ext5::ZERO);
        for j in 0..half {
            let (f0, f1, g0, g1) = (f[2 * j], f[2 * j + 1], g[2 * j], g[2 * j + 1]);
            h0 += f0 * g0;
            h2 += (f1 + f1 - f0) * (g1 + g1 - g0);
        }
        tr.absorb_ext(label, &[h0, h2]);
        let theta = tr.challenge_ext();
        f = fold(&f, theta);
        g = fold(&g, theta);
        rounds.push([h0, h2]);
        point.push(theta);
    }
    (rounds, point, g[0])
}

/// Replays a degree-2 sumcheck for `claim`; returns the challenge point and the final claim.
fn sumcheck_verify(tr: &mut Transcript, label: &[u8], rounds: &[[Ext5; 2]], mut claim: Ext5) -> (Vec<Ext5>, Ext5) {
    let mut point = Vec::with_capacity(rounds.len());
    for &[h0, h2] in rounds {
        tr.absorb_ext(label, &[h0, h2]);
        let theta = tr.challenge_ext();
        claim = interpolate_at(&[h0, claim - h0, h2], theta);
        point.push(theta);
    }
    (point, claim)
}

/// Proves `sum_{row, k} w[row, k] a[row] c[k]` for the ternary `w` (`rows x kp`); returns the evaluation point.
fn bilinear_prove(tr: &mut Transcript, w: &[i8], a: &[Ext5], c: &[Ext5]) -> (BilinearProof, Vec<Ext5>) {
    let (rows, kp) = (a.len(), c.len());
    assert_eq!(w.len(), rows * kp);
    let mut t = vec![Ext5::ZERO; kp];
    for row in 0..rows {
        let av = a[row];
        for (x, &wv) in t.iter_mut().zip(&w[row * kp..(row + 1) * kp]) {
            match wv {
                1 => *x += av,
                -1 => *x -= av,
                _ => {}
            }
        }
    }
    let (col_rounds, theta_col, t_at) = sumcheck_prove(tr, b"wf/col", c.to_vec(), t);
    tr.absorb_ext(b"wf/t_at", &[t_at]);
    let eq_col = eq_table(&theta_col);
    let w_theta = par_map(rows, |row| {
        let mut acc = Ext5::ZERO;
        for (&e, &wv) in eq_col.iter().zip(&w[row * kp..(row + 1) * kp]) {
            match wv {
                1 => acc += e,
                -1 => acc -= e,
                _ => {}
            }
        }
        acc
    });
    let (row_rounds, theta_row, w_at) = sumcheck_prove(tr, b"wf/row", a.to_vec(), w_theta);
    tr.absorb_ext(b"wf/w_at", &[w_at]);
    let mut point = theta_col;
    point.extend_from_slice(&theta_row);
    (BilinearProof { col_rounds, t_at, row_rounds, w_at }, point)
}

fn bilinear_verify(tr: &mut Transcript, pf: &BilinearProof, claim: Ext5, a: &[Ext5], c: &[Ext5]) -> Result<Vec<Ext5>, WfError> {
    if 1usize << pf.col_rounds.len() != c.len() || 1usize << pf.row_rounds.len() != a.len() {
        return Err(WfError::Shape);
    }
    let (theta_col, claim_col) = sumcheck_verify(tr, b"wf/col", &pf.col_rounds, claim);
    if claim_col != mle_eval(c, &theta_col) * pf.t_at {
        return Err(WfError::ColumnSumcheck);
    }
    tr.absorb_ext(b"wf/t_at", &[pf.t_at]);
    let (theta_row, claim_row) = sumcheck_verify(tr, b"wf/row", &pf.row_rounds, pf.t_at);
    if claim_row != mle_eval(a, &theta_row) * pf.w_at {
        return Err(WfError::RowSumcheck);
    }
    tr.absorb_ext(b"wf/w_at", &[pf.w_at]);
    let mut point = theta_col;
    point.extend_from_slice(&theta_row);
    Ok(point)
}

/// Phase 2 for an arbitrary published matrix: commits `e_committed` and the digits of `z`, and runs the
/// prover against `p`. The honest prover is [`prove_key_share`]; a prover whose `p` is not
/// `A_key S + e_committed - Q5 z` produces a proof that [`verify_key_share`] rejects.
pub fn prove_published(
    params: &WfParams,
    state: &KeyCommitState,
    a_key_seed: &Digest,
    e_committed: &[i8],
    z: &[i64],
    p: Vec<u64>,
    blinder_seed: &Digest,
) -> Option<(PublishedKeyShare, KeygenProof)> {
    let (k, kp) = (params.k, params.kp());
    if e_committed.len() != KEY_ROWS * k || z.len() != KEY_ROWS * k || p.len() != KEY_ROWS * k {
        return None;
    }
    let mut ez_col = vec![0i8; EZ_ROWS * kp];
    for i in 0..KEY_ROWS {
        ez_col[i * kp..i * kp + k].copy_from_slice(&e_committed[i * k..(i + 1) * k]);
        for kk in 0..k {
            for (j, &dg) in balanced_digits(z[i * k + kk]).iter().enumerate() {
                ez_col[(KEY_ROWS + j * KEY_ROWS + i) * kp + kk] = dg;
            }
        }
    }
    let tile = PackedTernaryTile::from_trits_padded(1, ez_col.len(), &ez_col, LOG_EZ + params.log_k)?;
    let (ez_state, _) = commit_ternary_packed(&params.ez_params, &tile, *blinder_seed);
    let ks = PublishedKeyShare { owner: state.owner, s_root: state.s_root(), ez_root: ez_state.root.clone(), p };

    let a_key = expand_key_a(a_key_seed);
    let mut tr = Transcript::new(b"dark-fhe-active/keygen-wf/v1");
    bind_statement(&mut tr, params, a_key_seed, &ks);
    let wts = weights(&mut tr, params, &a_key, &ks.p);
    // `v_s` is the inner product of the committed column with its weights.
    let t_s: Vec<Ext5> = {
        let mut t = vec![Ext5::ZERO; kp];
        for d in 0..D_LWE5 {
            let av = wts.a_s[d];
            for (x, &wv) in t.iter_mut().zip(&state.s_col[d * kp..(d + 1) * kp]) {
                match wv {
                    1 => *x += av,
                    -1 => *x -= av,
                    _ => {}
                }
            }
        }
        t
    };
    let v_s = t_s.iter().zip(&wts.c).fold(Ext5::ZERO, |acc, (&t, &c)| acc + t * c);
    tr.absorb_ext(b"wf/v_s", &[v_s]);
    let (sc_s, point_s) = bilinear_prove(&mut tr, &state.s_col, &wts.a_s, &wts.c);
    let (sc_ez, point_ez) = bilinear_prove(&mut tr, &ez_col, &wts.a_ez, &wts.c);
    let (_, open_s) = prove_open(&params.s_params, &state.s_state, &point_s, &mut tr);
    let (_, open_ez) = prove_open(&params.ez_params, &ez_state, &point_ez, &mut tr);
    Some((ks, KeygenProof { v_s, sc_s, sc_ez, open_s, open_ez }))
}

/// Phase 2: the honest key share `P = A_key S + E mod Q5` and its proof.
pub fn prove_key_share(
    params: &WfParams,
    state: &KeyCommitState,
    s: &[i8],
    e: &[i8],
    a_key_seed: &Digest,
    blinder_seed: &Digest,
) -> Option<(PublishedKeyShare, KeygenProof)> {
    let k = params.k;
    if s.len() != D_LWE5 * k || e.len() != KEY_ROWS * k {
        return None;
    }
    let ints = key_share_integers(&expand_key_a(a_key_seed), s, e, k);
    let p: Vec<u64> = ints.iter().map(|&v| zq::from_i64(v)).collect();
    let z: Vec<i64> = ints.iter().zip(&p).map(|(&v, &pv)| (v - pv as i64) / Q5 as i64).collect();
    prove_published(params, state, a_key_seed, e, &z, p, blinder_seed)
}

/// Accepts iff `proof` shows that `ks.p = A_key S + E mod Q5` for the ternary `S` committed in `ks.s_root`
/// and a ternary `E` committed in `ks.ez_root`.
pub fn verify_key_share(params: &WfParams, a_key_seed: &Digest, ks: &PublishedKeyShare, proof: &KeygenProof) -> Result<(), WfError> {
    if ks.p.len() != KEY_ROWS * params.k {
        return Err(WfError::Shape);
    }
    if ks.p.iter().any(|&v| v >= Q5) {
        return Err(WfError::Range);
    }
    let a_key = expand_key_a(a_key_seed);
    let mut tr = Transcript::new(b"dark-fhe-active/keygen-wf/v1");
    bind_statement(&mut tr, params, a_key_seed, ks);
    let wts = weights(&mut tr, params, &a_key, &ks.p);
    tr.absorb_ext(b"wf/v_s", &[proof.v_s]);
    let point_s = bilinear_verify(&mut tr, &proof.sc_s, proof.v_s, &wts.a_s, &wts.c)?;
    let point_ez = bilinear_verify(&mut tr, &proof.sc_ez, wts.rhs - proof.v_s, &wts.a_ez, &wts.c)?;
    verify_open(&params.s_params, &ks.s_root, &point_s, proof.sc_s.w_at, ColumnKind::Ternary, None, &proof.open_s, &mut tr)
        .map_err(WfError::OpenS)?;
    verify_open(&params.ez_params, &ks.ez_root, &point_ez, proof.sc_ez.w_at, ColumnKind::Ternary, None, &proof.open_ez, &mut tr)
        .map_err(WfError::OpenEz)
}

#[cfg(test)]
mod tests {
    use super::*;
    use dark_pouw::bonsai_ternary_pouw::Mlwe5Key;

    const K: usize = 6;

    fn setup() -> (WfParams, Vec<i8>, Vec<i8>, Digest) {
        let params = WfParams::setup(K, &[3u8; 32]).unwrap();
        let s = Mlwe5Key::keygen_share(K, 1, &[9u8; 32]);
        let e = sample_key_error(&[9u8; 32], 1, K);
        (params, s, e, [5u8; 32])
    }

    #[test]
    fn honest_key_share_verifies_and_matches_the_sample() {
        let (params, s, e, a_seed) = setup();
        let st = commit_key(&params, 1, &s, &[1u8; 32]).unwrap();
        let (ks, pf) = prove_key_share(&params, &st, &s, &e, &a_seed, &[2u8; 32]).unwrap();
        assert_eq!(verify_key_share(&params, &a_seed, &ks, &pf), Ok(()));
        let a = expand_key_a(&a_seed);
        let e_res: Vec<u64> = e.iter().map(|&v| zq::from_i64(v as i64)).collect();
        assert_eq!(ks.p, zq::add_vec(&zq::matmul_small_right(&a, KEY_ROWS, D_LWE5, &s, K), &e_res));
        // The proof is bound to the statement: another `A_key`, owner or matrix is rejected.
        assert!(verify_key_share(&params, &[6u8; 32], &ks, &pf).is_err());
        let mut other = ks.clone();
        other.owner = 2;
        assert!(verify_key_share(&params, &a_seed, &other, &pf).is_err());
        let mut other = ks.clone();
        other.p[7] = zq::add(other.p[7], 1);
        assert!(verify_key_share(&params, &a_seed, &other, &pf).is_err());
    }

    /// Published with an error entry of `2`, committed with that entry clipped to `1`.
    #[test]
    fn tooth_error_outside_ternary_range_is_rejected() {
        let (params, s, e, a_seed) = setup();
        let st = commit_key(&params, 1, &s, &[1u8; 32]).unwrap();
        let ints = key_share_integers(&expand_key_a(&a_seed), &s, &e, K);
        let mut bad = ints.clone();
        bad[3] += 2 - e[3] as i64;
        let p: Vec<u64> = bad.iter().map(|&v| zq::from_i64(v)).collect();
        let z: Vec<i64> = bad.iter().zip(&p).map(|(&v, &pv)| (v - pv as i64) / Q5 as i64).collect();
        let mut e_clipped = e.clone();
        e_clipped[3] = 1;
        let (ks, pf) = prove_published(&params, &st, &a_seed, &e_clipped, &z, p, &[2u8; 32]).unwrap();
        assert_eq!(verify_key_share(&params, &a_seed, &ks, &pf), Err(WfError::ColumnSumcheck));
        // The same prover with the entry actually equal to the committed `1` is accepted.
        let mut good = ints;
        good[3] += 1 - e[3] as i64;
        let p: Vec<u64> = good.iter().map(|&v| zq::from_i64(v)).collect();
        let z: Vec<i64> = good.iter().zip(&p).map(|(&v, &pv)| (v - pv as i64) / Q5 as i64).collect();
        let (ks, pf) = prove_published(&params, &st, &a_seed, &e_clipped, &z, p, &[2u8; 32]).unwrap();
        assert_eq!(verify_key_share(&params, &a_seed, &ks, &pf), Ok(()));
    }

    /// A key share that is not a ternary column cannot be committed at all.
    #[test]
    fn non_ternary_secret_has_no_commitment() {
        let (params, mut s, _, _) = setup();
        s[11] = 2;
        assert!(commit_key(&params, 1, &s, &[1u8; 32]).is_none());
    }

    /// A proof whose opened evaluation is shifted fails in the PCS, not in the sumcheck.
    #[test]
    fn tampered_proof_fields_are_rejected() {
        let (params, s, e, a_seed) = setup();
        let st = commit_key(&params, 1, &s, &[1u8; 32]).unwrap();
        let (ks, pf) = prove_key_share(&params, &st, &s, &e, &a_seed, &[2u8; 32]).unwrap();
        let mut t = pf.clone();
        t.v_s += Ext5::ONE;
        assert!(verify_key_share(&params, &a_seed, &ks, &t).is_err());
        let mut t = pf.clone();
        t.sc_ez.col_rounds[0][1] += Ext5::ONE;
        assert!(verify_key_share(&params, &a_seed, &ks, &t).is_err());
        let mut t = pf.clone();
        std::mem::swap(&mut t.open_s, &mut t.open_ez);
        assert!(verify_key_share(&params, &a_seed, &ks, &t).is_err());
    }
}
