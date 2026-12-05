//! Encryption and decryption (Praxis, Figures 9 and 10), streamed.
//!
//! Neither side holds the ciphertext: encryption writes each group element as it computes
//! it, and decryption reads each once, in order, into running sums. The layout below is this
//! crate's own (it is not the format of any other implementation):
//!
//! ```text
//! header   magic, context digest, seed, K^alpha = [alpha kappa]_T, authentication tag, message length,
//!          masked message
//! G1       for each left leg k1: F^{k1}_i first coordinates (i = 0..=N), then second
//!          quotient powers P^quo_k (k < Delta); remainder powers P^rem_k (k < Delta', nu !| k)
//!          cancellation column Y_i (i = 0..=N)
//! G2 x 2   (the plain copy, then the alpha-copy) for each right leg: H^leg_i first
//!          coordinates, second coordinates, the search base S^leg; quotient bases
//!          B^quo_{c,j} (chunk-major, then cell); remainder bases B^rem_{c,j}; the tie bases
//!          of TIE, then the cross bases of CROSS
//! ```
//!
//! The payload uses AES-256-GCM-SIV with the statement context as associated data.

use aes_gcm_siv::{aead::{AeadInPlace, KeyInit}, Aes256GcmSiv, Nonce, Tag};
use crate::bqs::Bqs;
use crate::forms::{self, CROSS, TIE};
use crate::params::{Layout, Params};
use crate::qap::{self, Division};
use crate::search::{self, Gt, SearchStats};
use anyhow::{ensure, Result};
use ark_bn254::{Bn254, Fq12, Fr, G1Affine, G1Projective, G2Affine, G2Projective};
use ark_ec::pairing::Pairing;
use ark_ec::scalar_mul::BatchMulPreprocessing;
use ark_ec::{AffineRepr, CurveGroup, PrimeGroup, VariableBaseMSM};
use ark_ff::{Field, One, PrimeField, UniformRand, Zero};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize, Compress, Validate};
use rand::{CryptoRng, Rng, RngCore};
use rayon::prelude::*;
use sha2::{Digest, Sha256};
use sha3::digest::{ExtendableOutput, Update, XofReader};
use sha3::Shake256;
use std::io::{Read, Write};
use std::time::Instant;

pub const MAGIC: &[u8; 8] = b"WENC0002";
/// Magic, context, seed, `K^alpha`, authentication tag, message length.
pub const HEADER_BYTES: usize = 8 + 32 + 32 + 384 + 16 + 8;
pub const MAX_MESSAGE: usize = 1 << 20;
const BATCH: usize = 1 << 14;

fn params_bytes(p: &Params) -> Vec<u8> {
    [p.ring_degree as u64, p.rows as u64, p.left_legs as u64, p.right_legs as u64, p.c0, p.g, p.quo_chunks as u64, p.rem_chunks as u64]
        .iter()
        .flat_map(|x| x.to_le_bytes())
        .collect()
}

/// The digest a ciphertext binds to: the statement, the parameters and the message length.
pub fn context(s: &Bqs, p: &Params, message_len: usize) -> [u8; 32] {
    let mut h = Sha256::new();
    Digest::update(&mut h, b"witness-enc/v2/context\0");
    Digest::update(&mut h, s.digest());
    Digest::update(&mut h, params_bytes(p));
    Digest::update(&mut h, (message_len as u64).to_le_bytes());
    h.finalize().into()
}

/// Derive the per-ciphertext AEAD key from the recovered target group element.
fn payload_cipher(k: &Gt) -> Aes256GcmSiv {
    let mut h = Shake256::default();
    h.update(b"witness-enc/v2/aes-256-gcm-siv");
    h.update(&search::gt_bytes(k));
    let mut key = [0; 32];
    XofReader::read(&mut h.finalize_xof(), &mut key);
    Aes256GcmSiv::new((&key).into())
}

/// `1, x, x^2, ..., x^(n-1)`.
fn powers(x: Fr, n: usize) -> Vec<Fr> {
    let mut v = Vec::with_capacity(n);
    let mut acc = Fr::one();
    for _ in 0..n {
        v.push(acc);
        acc *= x;
    }
    v
}

fn nonzero(rng: &mut (impl RngCore + CryptoRng)) -> Fr {
    loop {
        let x = Fr::rand(rng);
        if !x.is_zero() {
            return x;
        }
    }
}

/// The centered sampler `D_g` (Definition 5.3): `r_1..r_N, r*` uniform in `{2..g+1}` and
/// `r_0 = ceil(N (g+1) / 2) + r* - floor(sum r_i / 2)`.
pub fn sample_r(n: usize, g: u64, rng: &mut (impl RngCore + CryptoRng)) -> Vec<i128> {
    let mut r = vec![0i128; n + 1];
    let mut sum = 0i128;
    for x in r.iter_mut().skip(1) {
        *x = rng.gen_range(2..=g + 1) as i128;
        sum += *x;
    }
    let star = rng.gen_range(2..=g + 1) as i128;
    let ng = n as i128 * (g as i128 + 1);
    r[0] = (ng + 1) / 2 + star - sum / 2;
    r
}

/// The search center `c_w = floor(ceil(N (g+1)/2) + (g+3)/2 (1 + wt(w) - N/2))`.
pub fn center(n: usize, g: u64, weight: usize) -> i128 {
    let (n, g, wt) = (n as i128, g as i128, weight as i128);
    (n * (g + 1) + 1) / 2 + ((g + 3) * (2 * (1 + wt) - n)).div_euclid(4)
}

struct Writer<'a, W: Write> {
    out: &'a mut W,
    t1: BatchMulPreprocessing<G1Projective>,
    t2: BatchMulPreprocessing<G2Projective>,
    pub g1: u64,
    pub g2: u64,
}

impl<'a, W: Write> Writer<'a, W> {
    fn g1(&mut self, n: usize, f: impl Fn(usize) -> Fr + Sync) -> Result<()> {
        for start in (0..n).step_by(BATCH) {
            let s: Vec<Fr> = (start..(start + BATCH).min(n)).into_par_iter().map(&f).collect();
            for pt in self.t1.batch_mul(&s) {
                pt.serialize_compressed(&mut *self.out)?;
            }
            self.g1 += s.len() as u64;
        }
        Ok(())
    }
    fn g2(&mut self, n: usize, f: impl Fn(usize) -> Fr + Sync) -> Result<()> {
        for start in (0..n).step_by(BATCH) {
            let s: Vec<Fr> = (start..(start + BATCH).min(n)).into_par_iter().map(&f).collect();
            for pt in self.t2.batch_mul(&s) {
                pt.serialize_compressed(&mut *self.out)?;
            }
            self.g2 += s.len() as u64;
        }
        Ok(())
    }
}

/// What encryption did.
#[derive(Clone, Debug)]
pub struct EncryptReport {
    pub g1: u64,
    pub g2: u64,
    pub seconds_qap: f64,
    pub seconds_total: f64,
}

/// Encrypt `message` to the statement `s`. Takes no witness.
pub fn encrypt<W: Write>(
    s: &Bqs,
    p: &Params,
    message: &[u8],
    out: &mut W,
    rng: &mut (impl RngCore + CryptoRng),
) -> Result<EncryptReport> {
    encrypt_with(s, p, message, out, rng, true)
}

fn encrypt_with<W: Write>(
    s: &Bqs,
    p: &Params,
    message: &[u8],
    out: &mut W,
    rng: &mut (impl RngCore + CryptoRng),
    booleanity: bool,
) -> Result<EncryptReport> {
    let t0 = Instant::now();
    s.validate()?;
    ensure!(message.len() <= MAX_MESSAGE, "message longer than {MAX_MESSAGE} bytes");
    let l = Layout::new(&s.shape(), p)?;
    let n_unk = s.unknowns;
    let mut seed = [0u8; 32];
    rng.fill_bytes(&mut seed);
    let tau = loop {
        let t = Fr::rand(rng);
        if !qap::on_points(&l, t)? {
            break t;
        }
    };
    let at = qap::at_tau_with(s, &l, tau, booleanity)?;
    let rho = qap::Domain::new(l.domain)?.point(l.points - 1);
    let seconds_qap = t0.elapsed().as_secs_f64();

    let r = sample_r(n_unk, p.g, rng);
    let y: Vec<Fr> = (0..=n_unk).map(|_| Fr::rand(rng)).collect();
    let o12 = Fr::rand(rng);
    let o22 = nonzero(rng);
    let alpha = nonzero(rng);
    let pi = nonzero(rng);
    let s_kind = [nonzero(rng), nonzero(rng), nonzero(rng)];
    let ups = nonzero(rng);
    let zeta = [nonzero(rng), nonzero(rng), nonzero(rng)];
    let eta = [nonzero(rng), nonzero(rng), nonzero(rng)];
    let omega = p.omega();
    let eps = loop {
        let e = nonzero(rng);
        if (0..p.left_legs).all(|k1| !(Fr::one() + e * omega.pow([(2 * k1) as u64])).is_zero()) {
            break e;
        }
    };
    let eps_inv = eps.inverse().unwrap();
    let pis: Vec<Fr> = (0..p.left_legs)
        .map(|k1| pi * ups.pow([(2 * k1) as u64]) * (Fr::one() + eps * omega.pow([(2 * k1) as u64])))
        .collect();
    let s_leg: Vec<Fr> = (0..p.legs()).map(|leg| s_kind[p.kind(leg)] * ups.pow([p.leg_exponent(leg) as u64])).collect();
    let gamma: Vec<Fr> = pis.iter().flat_map(|pk| s_leg.iter().map(move |sl| *pk * sl)).collect();
    let kappa = gamma[0] * at.l_rho;
    let zv = forms::evaluations(&seed, n_unk, p, [-ups * omega.inverse().unwrap(), -ups, -omega * ups]);

    let key = Gt::generator() * kappa;
    let ctx = context(s, p, message.len());
    let mut masked = message.to_vec();
    let tag = payload_cipher(&key).encrypt_in_place_detached(Nonce::from_slice(&seed[..12]), &ctx, &mut masked)
        .map_err(|_| anyhow::anyhow!("payload encryption failed"))?;
    out.write_all(MAGIC)?;
    out.write_all(&ctx)?;
    out.write_all(&seed)?;
    (Gt::generator() * (alpha * kappa)).serialize_compressed(&mut *out)?;
    out.write_all(&tag)?;
    out.write_all(&(message.len() as u64).to_le_bytes())?;
    out.write_all(&masked)?;

    let count = 2 * (n_unk + 1);
    let mut wr = Writer {
        out,
        t1: BatchMulPreprocessing::new(G1Projective::generator(), count),
        t2: BatchMulPreprocessing::new(G2Projective::generator(), count),
        g1: 0,
        g2: 0,
    };
    // Left factors [F^{k1}_i Omega]_1 with F^{k1}_i = pi_{k1} (y_i, A_i(tau)).
    for pk in &pis {
        wr.g1(n_unk + 1, |i| *pk * y[i])?;
        wr.g1(n_unk + 1, |i| *pk * (y[i] * o12 + at.a[i] * o22))?;
    }
    let tau_pows = powers(tau, l.delta.max(l.delta_rem));
    let tau_pow = |k: usize| tau.pow([k as u64]);
    wr.g1(l.delta, |k| zeta[0] * tau_pows[k])?;
    let nu = l.nu;
    wr.g1(l.rem_powers(), |j| zeta[1] * tau_pows[j / (nu - 1) * nu + j % (nu - 1) + 1])?;
    wr.g1(n_unk + 1, |i| zeta[2] * y[i])?;

    let o22_inv = o22.inverse().unwrap();
    let zeta_inv = zeta.map(|z| z.inverse().unwrap());
    let p_ups = ups.pow([p.n() as u64]) - Fr::from(p.c0);
    let ups_pows = powers(ups, 2 * p.n() - 1);
    for copy in [Fr::one(), alpha] {
        for (leg, sl) in s_leg.iter().enumerate() {
            let ke = p.leg_exponent(leg) as u64;
            let (u_pow, wu_pow) = (ups.pow([ke]), (-omega * ups).pow([ke]));
            let v_kind = p.kind(leg) == 2;
            let theta = |i: usize| {
                let [zm, zc, zp] = zv[i];
                if v_kind {
                    u_pow * (eta[2] * zp - eta[0] * zm)
                } else {
                    u_pow * (eta[0] * zc + eta[1] * zp) - eps_inv * wu_pow * (eta[1] * zm + eta[2] * zc)
                }
            };
            // [Omega^{-1} H]_2 with H = (s (r_i + A_i) + theta_i, s (B_i - y_i)).
            wr.g2(n_unk + 1, |i| {
                let h2 = *sl * (at.b[i] - y[i]);
                copy * (*sl * (search::signed(r[i]) + at.a[i]) + theta(i) - o12 * o22_inv * h2)
            })?;
            wr.g2(n_unk + 1, |i| copy * *sl * (at.b[i] - y[i]) * o22_inv)?;
            wr.g2(1, |_| copy * *sl)?;
        }
        for j in 0..p.quo_chunks {
            let shift = tau_pow(j * l.delta) * zeta_inv[0];
            wr.g2(p.cells(), |c| {
                let zc = if c == 0 { at.z * (tau - rho) } else { at.z };
                copy * gamma[c] * zc * shift
            })?;
        }
        for j in 0..p.rem_chunks {
            let shift = at.z0 * tau_pow(j * l.delta_rem) * zeta_inv[1];
            wr.g2(p.cells(), |c| copy * gamma[c] * shift)?;
        }
        for a in TIE {
            let f = copy * pi * eta[a - 1] * p_ups * zeta_inv[2];
            wr.g2(p.n() - 1, |e| f * ups_pows[e])?;
        }
        for (a, iota) in CROSS {
            let ei = if iota > 0 { eps } else { eps_inv };
            let f = copy * pi * eta[a - 1] * ei * zeta_inv[2];
            wr.g2(2 * p.n() - 1, |e| f * ups_pows[e])?;
        }
    }
    wr.out.flush()?;
    Ok(EncryptReport { g1: wr.g1, g2: wr.g2, seconds_qap, seconds_total: t0.elapsed().as_secs_f64() })
}

fn read_points<A: AffineRepr + CanonicalDeserialize>(r: &mut impl Read, n: usize, validate: Validate) -> Result<Vec<A>> {
    let width = A::zero().compressed_size();
    let mut buf = vec![0u8; n * width];
    r.read_exact(&mut buf)?;
    buf.par_chunks_exact(width)
        .map(|b| A::deserialize_with_mode(b, Compress::Yes, validate).map_err(|e| anyhow::anyhow!("bad group element: {e}")))
        .collect()
}

/// `sum_i w_i P_i` over the next `w.len()` points.
fn bool_sum<A: AffineRepr + CanonicalDeserialize>(r: &mut impl Read, w: &[u8], v: Validate) -> Result<A::Group> {
    let mut acc = A::Group::zero();
    for start in (0..w.len()).step_by(BATCH) {
        let end = (start + BATCH).min(w.len());
        let pts = read_points::<A>(r, end - start, v)?;
        acc += pts
            .par_iter()
            .zip(&w[start..end])
            .filter(|(_, b)| **b == 1)
            .map(|(p, _)| p.into_group())
            .reduce(A::Group::zero, |a, b| a + b);
    }
    Ok(acc)
}

/// The MSMs `sum_k coeffs[s][k] P_k` for several coefficient vectors over the next `n` points.
fn msms<A: AffineRepr<ScalarField = Fr> + CanonicalDeserialize>(
    r: &mut impl Read,
    n: usize,
    coeffs: &[Vec<Fr>],
    v: Validate,
) -> Result<Vec<A::Group>>
where
    A::Group: VariableBaseMSM<MulBase = A>,
{
    let mut acc = vec![A::Group::zero(); coeffs.len()];
    for start in (0..n).step_by(BATCH) {
        let end = (start + BATCH).min(n);
        let pts = read_points::<A>(r, end - start, v)?;
        for (a, c) in acc.iter_mut().zip(coeffs) {
            let sc: Vec<Fr> = (start..end).map(|k| c.get(k).copied().unwrap_or_default()).collect();
            *a += A::Group::msm(&pts, &sc).map_err(|_| anyhow::anyhow!("MSM length"))?;
        }
    }
    Ok(acc)
}

/// A decryptor's assignment: a Boolean witness, or (for attack simulation) field values.
#[derive(Clone, Copy)]
enum Assign<'a> {
    Bits(&'a [u8]),
    Field(&'a [Fr]),
}

impl Assign<'_> {
    fn len(&self) -> usize {
        match self {
            Assign::Bits(w) => w.len(),
            Assign::Field(w) => w.len(),
        }
    }
    fn field(&self) -> Vec<Fr> {
        match self {
            Assign::Bits(w) => w.iter().map(|b| Fr::from(*b as u64)).collect(),
            Assign::Field(w) => w.to_vec(),
        }
    }
    /// `sum_i w_i P_i` over the next `len` points.
    fn sum<A: AffineRepr<ScalarField = Fr> + CanonicalDeserialize>(&self, r: &mut impl Read, v: Validate) -> Result<A::Group>
    where
        A::Group: VariableBaseMSM<MulBase = A>,
    {
        match self {
            Assign::Bits(w) => bool_sum::<A>(r, w, v),
            Assign::Field(w) => Ok(msms::<A>(r, w.len(), &[w.to_vec()], v)?[0]),
        }
    }
}

#[derive(Clone, Debug)]
pub struct DecryptOptions {
    /// Memory for the search's baby-step table.
    pub max_table_bytes: usize,
    /// Override the baby-step count.
    pub babies: Option<usize>,
    /// Check every group element's subgroup membership while reading.
    pub validate_points: bool,
    /// Stop the search after about this many giant steps. `None` searches the whole bound, as
    /// correctness needs; a cap only makes sense for attack simulation, where a non-witness
    /// would otherwise search `(N + 1)(g + 1)` exhaustively.
    pub max_giant_steps: Option<u64>,
}

impl Default for DecryptOptions {
    fn default() -> Self {
        DecryptOptions { max_table_bytes: 8 << 30, babies: None, validate_points: true, max_giant_steps: None }
    }
}

#[derive(Clone, Debug, Default)]
pub struct DecryptReport {
    pub search: SearchStats,
    pub t: Option<i128>,
    pub seconds_prepare: f64,
    pub seconds_combine: f64,
    pub seconds_search: f64,
}

/// The outcome of a decryption attempt.
pub enum Outcome {
    /// The recovered key authenticated the message and its associated context.
    Message(Vec<u8>),
    /// The ciphertext did not open: no integer within the search bound fits, the recovered key
    /// fails to authenticate the payload, or `xi_key(w) = 0`. These are not told apart, so the outcome of
    /// decrypting an untrusted ciphertext with a witness carries one bit, not three.
    Refused,
}

/// Decrypt with a witness of `s`. Refuses an assignment that is not a witness before reading
/// any group element.
pub fn decrypt(
    s: &Bqs,
    p: &Params,
    w: &[u8],
    input: &mut impl Read,
    opts: &DecryptOptions,
) -> Result<(Outcome, DecryptReport)> {
    s.check(w)?;
    decrypt_inner(s, p, Assign::Bits(w), input, opts, Division::Exact, true, None)
}

/// Decrypt with any Boolean assignment, witness or not: the quotients drop their remainders
/// and forbidden coefficients, which is the best a decryptor without a witness can compute
/// along the honest path. For negative tests: for a non-witness this must refuse.
pub fn decrypt_forced(
    s: &Bqs,
    p: &Params,
    w: &[u8],
    input: &mut impl Read,
    opts: &DecryptOptions,
) -> Result<(Outcome, DecryptReport)> {
    ensure!(w.len() == s.unknowns + 1 && w[0] == 1 && w.iter().all(|b| *b <= 1), "not a Boolean assignment");
    decrypt_inner(s, p, Assign::Bits(w), input, opts, Division::Truncating, true, None)
}

/// Decrypt with an assignment of arbitrary field values, as an attacker who satisfies the
/// constraints with non-Boolean values would: truncating quotients, full multi-scalar sums, and
/// a search of `|t| <= bound` around `center` (the attacker's `r(w)` is not centred like a
/// witness's). For negative tests of the QAP's Booleanity points.
pub fn decrypt_field(
    s: &Bqs,
    p: &Params,
    w: &[Fr],
    input: &mut impl Read,
    opts: &DecryptOptions,
    center: i128,
    bound: u128,
) -> Result<(Outcome, DecryptReport)> {
    ensure!(w.len() == s.unknowns + 1 && w[0] == Fr::one(), "an assignment has N + 1 entries and w_0 = 1");
    decrypt_inner(s, p, Assign::Field(w), input, opts, Division::Truncating, true, Some((center, bound)))
}

/// The scheme with the QAP's Booleanity points removed, for one negative test: it shows that
/// without them a non-Boolean solution of a false statement decrypts. Never use it otherwise.
#[cfg(feature = "insecure-ablation")]
pub mod ablation {
    use super::*;

    pub fn encrypt_without_booleanity<W: Write>(
        s: &Bqs,
        p: &Params,
        message: &[u8],
        out: &mut W,
        rng: &mut (impl RngCore + CryptoRng),
    ) -> Result<EncryptReport> {
        encrypt_with(s, p, message, out, rng, false)
    }

    pub fn decrypt_field_without_booleanity(
        s: &Bqs,
        p: &Params,
        w: &[Fr],
        input: &mut impl Read,
        opts: &DecryptOptions,
        center: i128,
        bound: u128,
    ) -> Result<(Outcome, DecryptReport)> {
        ensure!(w.len() == s.unknowns + 1 && w[0] == Fr::one(), "an assignment has N + 1 entries and w_0 = 1");
        decrypt_inner(s, p, Assign::Field(w), input, opts, Division::Truncating, false, Some((center, bound)))
    }
}

#[allow(clippy::too_many_arguments)]
fn decrypt_inner(
    s: &Bqs,
    p: &Params,
    w: Assign,
    input: &mut impl Read,
    opts: &DecryptOptions,
    mode: Division,
    booleanity: bool,
    search_range: Option<(i128, u128)>,
) -> Result<(Outcome, DecryptReport)> {
    let t0 = Instant::now();
    let mut rep = DecryptReport::default();
    s.validate()?;
    let l = Layout::new(&s.shape(), p)?;
    let v = if opts.validate_points { Validate::Yes } else { Validate::No };
    let mut magic = [0u8; 8];
    input.read_exact(&mut magic)?;
    ensure!(&magic == MAGIC, "not a witness-enc v2 ciphertext");
    let mut ctx = [0u8; 32];
    input.read_exact(&mut ctx)?;
    let mut seed = [0u8; 32];
    input.read_exact(&mut seed)?;
    let k_alpha = Gt::deserialize_compressed(&mut *input)?;
    if opts.validate_points {
        ensure!(k_alpha.0.pow(Fr::MODULUS) == Fq12::one(), "target element outside prime-order subgroup");
    }
    let mut tag = [0; 16];
    input.read_exact(&mut tag)?;
    let mut len = [0u8; 8];
    input.read_exact(&mut len)?;
    let len = u64::from_le_bytes(len) as usize;
    ensure!(len <= MAX_MESSAGE, "message length");
    ensure!(ctx == context(s, p, len), "ciphertext is for another statement, parameters or length");
    let mut masked = vec![0u8; len];
    input.read_exact(&mut masked)?;

    ensure!(w.len() == s.unknowns + 1, "assignment length");
    let wf = w.field();
    let z = match w {
        Assign::Bits(b) => forms::witness_form(&seed, b, p),
        Assign::Field(f) => forms::witness_form_field(&seed, f, p),
    };
    let wt = forms::weights(&z, p)?;
    let xi_key = wt.cells[0];
    if xi_key.is_zero() {
        // Probability 2/q for an honest ciphertext. Reported as a refusal, like every other way
        // a ciphertext fails to open, so the outcome reveals as little as it can.
        return Ok((Outcome::Refused, rep));
    }
    let q = qap::quotients_with(s, &l, &wf, mode, booleanity)?;
    let x = forms::cancellation(&z, &wt, p)?;
    rep.seconds_prepare = t0.elapsed().as_secs_f64();
    let t1 = Instant::now();

    // G1 side.
    let mut f_k1 = Vec::with_capacity(p.left_legs);
    for _ in 0..p.left_legs {
        let a = w.sum::<G1Affine>(input, v)?;
        let b = w.sum::<G1Affine>(input, v)?;
        f_k1.push([a, b]);
    }
    let f_leg: Vec<[G1Projective; 2]> = (0..p.legs())
        .map(|leg| {
            let mut acc = [G1Projective::zero(); 2];
            for (k1, f) in f_k1.iter().enumerate() {
                let xi = wt.cells[k1 * p.legs() + leg];
                acc[0] += f[0] * xi;
                acc[1] += f[1] * xi;
            }
            acc
        })
        .collect();
    let chunk = |poly: &[Fr], j: usize, width: usize| -> Vec<Fr> {
        (0..width).map(|k| poly.get(j * width + k).copied().unwrap_or_default()).collect()
    };
    let mut quo_coeffs = vec![];
    for j in 0..p.quo_chunks {
        quo_coeffs.push(chunk(&q.key, j, l.delta));
    }
    for j in 0..p.quo_chunks {
        quo_coeffs.push(chunk(&q.other, j, l.delta));
    }
    let p_quo = msms::<G1Affine>(input, l.delta, &quo_coeffs, v)?;
    let nu = l.nu;
    let rem_coeffs: Vec<Vec<Fr>> = (0..p.rem_chunks)
        .map(|j| {
            let c = chunk(&q.rem, j, l.delta_rem);
            (0..l.rem_powers()).map(|i| c[i / (nu - 1) * nu + i % (nu - 1) + 1]).collect()
        })
        .collect();
    let p_rem = msms::<G1Affine>(input, l.rem_powers(), &rem_coeffs, v)?;
    let y_w = w.sum::<G1Affine>(input, v)?;

    // G2 side, twice.
    let mut comb = || -> Result<(Gt, Gt)> {
        let mut pairs: Vec<(G1Projective, G2Projective)> = vec![];
        let mut search_pairs: Vec<(G1Projective, G2Projective)> = vec![];
        for fl in &f_leg {
            let h1 = w.sum::<G2Affine>(input, v)?;
            let h2 = w.sum::<G2Affine>(input, v)?;
            let sb = read_points::<G2Affine>(input, 1, v)?[0];
            pairs.push((fl[0], h1));
            pairs.push((fl[1], h2));
            search_pairs.push((fl[0], sb.into_group()));
        }
        for j in 0..p.quo_chunks {
            let pts = read_points::<G2Affine>(input, p.cells(), v)?;
            let key = pts[0] * xi_key;
            let other = G2Projective::msm(&pts[1..], &wt.cells[1..]).map_err(|_| anyhow::anyhow!("MSM length"))?;
            pairs.push((-p_quo[j], key));
            pairs.push((-p_quo[p.quo_chunks + j], other));
        }
        for prem in p_rem.iter() {
            let pts = read_points::<G2Affine>(input, p.cells(), v)?;
            let b = G2Projective::msm(&pts, &wt.cells).map_err(|_| anyhow::anyhow!("MSM length"))?;
            pairs.push((-*prem, b));
        }
        let mut b_w = G2Projective::zero();
        for (k, xk) in x.iter().enumerate() {
            let count = if k < TIE.len() { p.n() - 1 } else { 2 * p.n() - 1 };
            ensure!(xk.len() <= count, "cancellation polynomial {k} has degree {} >= {count}", xk.len());
            b_w += msms::<G2Affine>(input, count, std::slice::from_ref(xk), v)?[0];
        }
        pairs.push((-y_w, b_w));
        let pair = |ps: Vec<(G1Projective, G2Projective)>| {
            let (a, b): (Vec<_>, Vec<_>) = ps.into_iter().unzip();
            Bn254::multi_pairing(G1Projective::normalize_batch(&a), G2Projective::normalize_batch(&b))
        };
        Ok((pair(pairs), pair(search_pairs)))
    };
    let (lam, psi) = comb()?;
    let (lam_a, psi_a) = comb()?;
    let mut extra = [0u8; 1];
    ensure!(input.read(&mut extra)? == 0, "trailing ciphertext bytes");
    rep.seconds_combine = t1.elapsed().as_secs_f64();

    let t2 = Instant::now();
    let n_unk = s.unknowns;
    let (c_w, bound) = match (w, search_range) {
        (_, Some(cb)) => cb,
        (Assign::Bits(b), None) => (center(n_unk, p.g, b[1..].iter().filter(|x| **x == 1).count()), (n_unk as u128 + 1) * (p.g as u128 + 1)),
        (Assign::Field(_), None) => anyhow::bail!("a field assignment needs an explicit search range"),
    };
    let target = lam_a - k_alpha * xi_key - psi_a * search::signed(c_w);
    let spread = p.g as f64 * ((1.0 + n_unk as f64 / 4.0) / 12.0).sqrt();
    let babies = opts.babies.unwrap_or_else(|| search::baby_steps_for(spread, opts.max_table_bytes));
    let (t, st) = search::search_capped(psi_a, target, bound, babies, opts.max_giant_steps);
    rep.search = st;
    rep.t = t;
    rep.seconds_search = t2.elapsed().as_secs_f64();
    let Some(t) = t else { return Ok((Outcome::Refused, rep)) };
    let key = (lam - psi * search::signed(c_w + t)) * xi_key.inverse().unwrap();
    if payload_cipher(&key).decrypt_in_place_detached(Nonce::from_slice(&seed[..12]), &ctx, &mut masked, Tag::from_slice(&tag)).is_err() {
        return Ok((Outcome::Refused, rep));
    }
    Ok((Outcome::Message(masked), rep))
}
