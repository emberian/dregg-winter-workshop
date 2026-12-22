// SPDX-License-Identifier: AGPL-3.0-or-later
//! Confidential 64-bit transfers between accounts that hold their own keys, with no bootstrapping
//! and no homomorphic multiplication: one [`crate::lnp_lite`] proof by the sender.
//!
//! **Encryption.** Module-LWE over `Ring71 = Z_p[X]/Phi_71` with a public `A in R^{k x k}`:
//! `pk = b = A s + e`, and a message polynomial `m` (one bit of the balance per coefficient
//! `0..64`) is encrypted as `u = A^T rho + e_1`, `w = <b, rho> + e_2 + Delta m`, `Delta = p >> t`.
//! Ciphertexts add, and so do their messages coefficient by coefficient: after `K` credits a
//! coefficient holds a count in `[0, K + 1]`, and the balance is `sum_i 2^i m_i`.
//!
//! **Transfer.** The sender, who knows `sk_S`, publishes a fresh encryption `ct'` of the bits of
//! the new balance `s'` under its own key and an encryption `ct_v` of the bits of the amount `v`
//! under the receiver's key, and proves in zero knowledge, about the balance ciphertext `ct_s` on
//! record:
//!
//! * `b_S = A sk + e_pk` (the key of the account);
//! * `w_s - <u_s, sk> = Delta m_s + e_s` with every coefficient of `m_s` in `[0, 2^c)` and every
//!   coefficient of `e_s` in `[-2^(n-1), 2^(n-1))`, both through committed bits, so `m_s` is the
//!   one plaintext of `ct_s` (`2^n <= Delta`, `2^c <= 2^t`);
//! * `ct'` and `ct_v` are encryptions of bit polynomials `S'` and `V` supported on `0..64`;
//! * `value(m_s) = v + s'` over the integers, as two 32-bit halves with a committed carry (each
//!   half stays below `2^45`, far from `p`). A second carry and a 64-bit decomposition bound
//!   the sum itself. A credited balance above `u64::MAX` can be read but cannot be spent.
//!   A ledger should enforce total issuance at most `u64::MAX` and consume each sender state once.
//!
//! The record then becomes `ct'` for the sender and `ct_r + ct_v` for the receiver. A transfer
//! above the balance has no witness. Nobody evaluates a circuit on ciphertexts.
//!
//! **Worst-case decryption.** LNP-Lite bounds the extracted witness by `W^2 = s_proven_sq`. A
//! coefficient of a product in `Ring71` is a difference of two cyclic correlations, so the noise
//! of an accepted `ct_v` under an honest receiver key is at most
//! `W (1 + 2 sqrt(||e_pk||^2 + ||sk||^2))` ([`TransferParams::fresh_noise_bound`]). With at most
//! [`TransferParams::max_credits`] credits between two transfers of the owner the phase noise of a
//! record stays inside the proved range of `e_s`, so every accepted record decrypts to the sum of
//! its messages.
//!
//! Only locally encrypted or verified records can reach the secret-key operations. Use
//! [`verify_before_decrypt`] to read an individual incoming amount. The guarantees assume
//! honest registered keys and CRS, a fresh transcript in the ledger context, and sound
//! extraction of the LNP-Lite relation. See `Dsig.Crypto.ConfTransferSound`.
//!
//! This is the account-key model (the sender proves about its own balance). It is not the model of
//! ePrint 2026/3392, where one evaluator works on ciphertexts under a network key and nobody holds
//! a witness for a balance.

use alloc::vec;
use alloc::vec::Vec;

use dsig_field::fp::{Fp, P};
use dsig_field::rng::XofRng;
use dsig_field::transcript::{Transcript, WordChannel};

use crate::jl::ceil_sqrt;
use crate::lnp_lite::{
    LnpError, LnpLiteCrs, LnpLiteProof, LnpLiteShape, LnpLiteStats, LnpSegment, LnpStatement, LnpTamper,
    prove_lnp_lite_tampered, verify_lnp_lite,
};
use crate::mlwe_hiding::mlwe_hiding_meets_tier;
use crate::ring71::{
    DEG71, RING71_WIRE_BYTES, Ring71Coeff, Ring71Ntt, SecurityTier, centered_fp, dot71, sample_uniform71,
};

/// Bits of a balance.
pub const BALANCE_BITS: usize = 64;
/// `Delta = p >> MSG_SHIFT`: a coefficient of a message is read modulo `2^MSG_SHIFT`.
pub const MSG_SHIFT: u32 = 16;
/// Bits of the proved range of the phase noise: `e_s in [-2^(NOISE_BITS-1), 2^(NOISE_BITS-1))`.
pub const NOISE_BITS: usize = 29;
/// Bits of a coefficient of the balance on record: counts in `[0, 2^COUNT_BITS)`.
pub const COUNT_BITS: usize = 8;

const LABEL_STMT: &[u8] = b"dsig-lattice-pcs/conf-transfer/v1/statement";
const LABEL_NU: &[u8] = b"dsig-lattice-pcs/conf-transfer/nu";

/// `Delta`.
pub const fn delta() -> u64 {
    P >> MSG_SHIFT
}

#[derive(Clone, Debug)]
pub struct TransferParams {
    tier: SecurityTier,
    /// Module rank `k`.
    rank: usize,
    shape: LnpLiteShape,
}

/// Public matrix and proof parameters.
pub struct TransferCrs {
    /// `A[i][j]`.
    a: Vec<Vec<Ring71Ntt>>,
    tier: SecurityTier,
    seed: [u8; 32],
    lnp: LnpLiteCrs,
}

pub struct SecretKey {
    owner: PublicKey,
    s: Vec<Ring71Coeff>,
    e: Vec<Ring71Coeff>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicKey {
    seed: [u8; 32],
    tier: SecurityTier,
    b: Vec<Ring71Coeff>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ciphertext {
    pub u: Vec<Ring71Coeff>,
    pub w: Ring71Coeff,
}

/// A balance on record and the credits added to it since its owner last wrote it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Record {
    owner: PublicKey,
    ct: Ciphertext,
    credits: u32,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Transfer {
    /// The sender's new balance under its own key.
    pub ct_new: Ciphertext,
    /// The amount under the receiver's key.
    pub ct_amount: Ciphertext,
    pub proof: LnpLiteProof,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TransferError {
    /// The amount exceeds the balance, or the balance does not fit 64 bits.
    Balance,
    /// The record does not decrypt inside the proved ranges.
    Record,
    Prove(LnpError),
}

struct EncRand {
    rho: Vec<Ring71Coeff>,
    e1: Vec<Ring71Coeff>,
    e2: Ring71Coeff,
}

fn small_ring(rng: &mut XofRng) -> Ring71Coeff {
    // Centered binomial, eta = 1: -1, 0, 1 with probabilities 1/4, 1/2, 1/4.
    let mut c = [0i64; DEG71];
    let wide = |rng: &mut XofRng| rng.next_u64() as u128 | (rng.next_u64() as u128) << 64;
    let (a, b) = (wide(rng), wide(rng));
    for (i, v) in c.iter_mut().enumerate() {
        *v = ((a >> i) & 1) as i64 - ((b >> i) & 1) as i64;
    }
    Ring71Coeff::from_signed(&c)
}

fn small_vec(rng: &mut XofRng, n: usize) -> Vec<Ring71Coeff> {
    (0..n).map(|_| small_ring(rng)).collect()
}

fn ntt_vec(v: &[Ring71Coeff]) -> Vec<Ring71Ntt> {
    v.iter().map(Ring71Coeff::to_ntt).collect()
}

fn ones() -> Ring71Coeff {
    Ring71Coeff([Fp::ONE; DEG71])
}

fn bit_ring(bits: impl Fn(usize) -> bool) -> Ring71Coeff {
    Ring71Coeff(core::array::from_fn(|i| if bits(i) { Fp::ONE } else { Fp::ZERO }))
}

/// The bit polynomial of a 64-bit value.
pub fn value_ring(v: u64) -> Ring71Coeff {
    bit_ring(|i| i < BALANCE_BITS && (v >> i) & 1 == 1)
}

/// `sum_i 2^i m_i` of decrypted coefficients. The final six coefficients are
/// padding. Issuance zeros them and both fresh outputs prove zero padding.
pub fn value_of(m: &[u64; DEG71]) -> u128 {
    m[..BALANCE_BITS].iter().enumerate().map(|(i, &c)| (c as u128) << i).sum()
}

impl Ciphertext {
    fn add(&self, o: &Self) -> Self {
        assert_eq!(self.u.len(), o.u.len());
        Self { u: self.u.iter().zip(&o.u).map(|(a, b)| a.add(b)).collect(), w: self.w.add(&o.w) }
    }

    pub fn wire_bytes(&self) -> usize {
        (self.u.len() + 1) * RING71_WIRE_BYTES
    }

    fn absorb<T: WordChannel>(&self, tr: &mut T, label: &[u8]) {
        for e in self.u.iter().chain(core::iter::once(&self.w)) {
            tr.absorb_bytes(label, &e.to_wire_bytes());
        }
    }
}

impl TransferParams {
    /// Least rank whose key and encryption samples meet `tier` under the crate's Module-LWE
    /// estimate, sized for coefficients uniform on `{0, 1}` (standard deviation `1/2`, below the
    /// `1/sqrt(2)` of the centered binomial used here).
    pub fn rank_for(tier: SecurityTier) -> usize {
        let mut k = 1usize;
        while !mlwe_hiding_meets_tier(k + 1, 2 * k + 1, 1, tier) {
            k += 1;
        }
        k
    }

    pub fn new(tier: SecurityTier) -> Option<Self> {
        Self::build(tier, Self::rank_for(tier), true)
    }

    pub fn rank(&self) -> usize {
        self.rank
    }

    pub fn shape(&self) -> &LnpLiteShape {
        &self.shape
    }

    /// `bits = false` leaves the bit rings unchecked; only a test of the verifier uses it.
    fn build(tier: SecurityTier, rank: usize, bits: bool) -> Option<Self> {
        let small = 6 * rank + 2;
        let bin = NOISE_BITS + COUNT_BITS + 4;
        let segments = [LnpSegment { rings: small, inf: 1 }, LnpSegment { rings: bin, inf: 1 }];
        // V, S', the normalized balance and the carries use at most 3*64 + 10
        // bits altogether. Three full rings cover them, including the two carries.
        const { assert!(3 * BALANCE_BITS + COUNT_BITS + 2 <= 3 * DEG71) };
        let s_bound_sq = ((small + bin - 1) * DEG71) as u128;
        let shape = LnpLiteShape::new_with_binary(tier, &segments, s_bound_sq, &[false, bits])?;
        let p = Self { tier, rank, shape };
        // The proved noise range lies inside the decoding radius, and a count fits a coefficient.
        ((1u64 << NOISE_BITS) <= delta() && COUNT_BITS as u32 <= MSG_SHIFT && p.max_credits() >= 1).then_some(p)
    }

    // Witness layout: `sk, e_pk, rho_1, e_11, e_12, rho_2, e_21, e_22`, then the bit rings
    // `E_0.., M_0.., V, S', C, normalized balance`.
    fn off_sk(&self) -> usize {
        0
    }
    fn off_epk(&self) -> usize {
        self.rank
    }
    fn off_rho(&self, which: usize) -> usize {
        2 * self.rank + which * (2 * self.rank + 1)
    }
    fn off_e1(&self, which: usize) -> usize {
        self.off_rho(which) + self.rank
    }
    fn off_e2(&self, which: usize) -> usize {
        self.off_rho(which) + 2 * self.rank
    }
    fn off_noise(&self) -> usize {
        6 * self.rank + 2
    }
    fn off_count(&self) -> usize {
        self.off_noise() + NOISE_BITS
    }
    fn off_v(&self) -> usize {
        self.off_count() + COUNT_BITS
    }
    fn off_new(&self) -> usize {
        self.off_v() + 1
    }
    fn off_carry(&self) -> usize {
        self.off_v() + 2
    }

    fn off_balance(&self) -> usize {
        self.off_carry() + 1
    }

    /// `W`: the proved `l_2` bound of an extracted witness.
    pub fn witness_bound(&self) -> u128 {
        ceil_sqrt(self.shape.s_proven_sq)
    }

    /// Bound on `sqrt(||e_pk||^2 + ||sk||^2)` of an honest key (coefficients in `{-1, 0, 1}`).
    pub fn key_bound(&self) -> u128 {
        ceil_sqrt((2 * self.rank * DEG71) as u128)
    }

    /// Bound on the phase noise of any accepted fresh ciphertext under an honest key.
    pub fn fresh_noise_bound(&self) -> u128 {
        self.witness_bound() * (1 + 2 * self.key_bound())
    }

    /// Credits a record takes between two writes by its owner with every phase still inside the
    /// proved range and every count inside its bits.
    pub fn max_credits(&self) -> u32 {
        let by_noise = ((1u128 << (NOISE_BITS - 1)) - 1) / self.fresh_noise_bound();
        let by_count = (1u128 << COUNT_BITS) - 1;
        (by_noise.min(by_count) as u32).saturating_sub(1)
    }
}

impl TransferCrs {
    pub fn setup(params: &TransferParams, seed: [u8; 32]) -> Self {
        let mut rng = XofRng::from_seed(seed);
        let k = params.rank;
        let a = (0..k)
            .map(|_| (0..k).map(|_| Ring71Coeff(core::array::from_fn(|_| rng.fp())).to_ntt()).collect())
            .collect();
        let mut lnp_seed = [0u8; 32];
        rng.fill(&mut lnp_seed);
        Self { a, seed, tier: params.tier, lnp: LnpLiteCrs::setup(&params.shape, lnp_seed) }
    }

    fn matches(&self, params: &TransferParams, pk: &PublicKey) -> bool {
        self.tier == params.tier
            && self.a.len() == params.rank
            && self.seed == pk.seed
            && pk.tier == params.tier
            && pk.b.len() == params.rank
    }

    fn a_times(&self, v: &[Ring71Ntt]) -> Vec<Ring71Coeff> {
        self.a.iter().map(|row| dot71(row, v)).collect()
    }

    fn at_times(&self, v: &[Ring71Ntt]) -> Vec<Ring71Coeff> {
        let k = self.a.len();
        (0..k)
            .map(|i| {
                let col: Vec<Ring71Ntt> = (0..k).map(|j| self.a[j][i]).collect();
                dot71(&col, v)
            })
            .collect()
    }
}

/// Create the key pair for this CRS. Panics if the parameters do not match it.
pub fn keygen(params: &TransferParams, crs: &TransferCrs, rng: &mut XofRng) -> (SecretKey, PublicKey) {
    assert_eq!(crs.tier, params.tier);
    assert_eq!(crs.a.len(), params.rank);
    let s = small_vec(rng, params.rank);
    let e = small_vec(rng, params.rank);
    let b = crs.a_times(&ntt_vec(&s)).iter().zip(&e).map(|(x, y)| x.add(y)).collect();
    let pk = PublicKey { b, seed: crs.seed, tier: params.tier };
    (SecretKey { s, e, owner: pk.clone() }, pk)
}

fn encrypt_with(crs: &TransferCrs, pk: &PublicKey, msg: &Ring71Coeff, r: &EncRand) -> Ciphertext {
    let rho = ntt_vec(&r.rho);
    let u = crs.at_times(&rho).iter().zip(&r.e1).map(|(x, y)| x.add(y)).collect();
    let w = dot71(&ntt_vec(&pk.b), &rho).add(&r.e2).add(&msg.scale(Fp::new(delta())));
    Ciphertext { u, w }
}

impl Record {
    pub fn ciphertext(&self) -> &Ciphertext {
        &self.ct
    }

    pub fn credits(&self) -> u32 {
        self.credits
    }

    /// Read an issued or publicly verified record with its owner's key.
    pub fn balance(&self, sk: &SecretKey) -> Option<u128> {
        (self.owner == sk.owner).then(|| decrypt(sk, &self.ct))
    }
}

/// Issue a fresh record. Issuance authorization belongs to the ledger.
/// Panics if the public key or parameters belong to another CRS.
pub fn encrypt(params: &TransferParams, crs: &TransferCrs, pk: &PublicKey, value: u64, rng: &mut XofRng) -> Record {
    assert!(crs.matches(params, pk));
    let r = EncRand { rho: small_vec(rng, params.rank), e1: small_vec(rng, params.rank), e2: small_ring(rng) };
    Record { owner: pk.clone(), ct: encrypt_with(crs, pk, &value_ring(value), &r), credits: 0 }
}

fn phase(sk: &SecretKey, ct: &Ciphertext) -> Ring71Coeff {
    ct.w.sub(&dot71(&ntt_vec(&ct.u), &ntt_vec(&sk.s)))
}

/// The coefficients of the message and of the noise of `ct`.
fn decrypt_with_noise(sk: &SecretKey, ct: &Ciphertext) -> ([u64; DEG71], [i64; DEG71]) {
    let ph = phase(sk, ct);
    let d = delta() as u128;
    let mut m = [0u64; DEG71];
    let mut e = [0i64; DEG71];
    for i in 0..DEG71 {
        let x = ph.0[i].value() as u128;
        let q = (x + d / 2) / d;
        m[i] = (q & ((1u128 << MSG_SHIFT) - 1)) as u64;
        e[i] = centered_fp(ph.0[i] - Fp::new(delta()) * Fp::new(m[i]));
    }
    (m, e)
}

/// The balance a record holds.
fn decrypt(sk: &SecretKey, ct: &Ciphertext) -> u128 {
    value_of(&decrypt_with_noise(sk, ct).0)
}

fn absorb_statement<T: WordChannel>(
    tr: &mut T,
    crs: &TransferCrs,
    pk_s: &PublicKey,
    pk_r: &PublicKey,
    ct_s: &Ciphertext,
    ct_new: &Ciphertext,
    ct_amount: &Ciphertext,
) {
    tr.absorb_bytes(LABEL_STMT, &crs.seed);
    for e in pk_s.b.iter().chain(&pk_r.b) {
        tr.absorb_bytes(LABEL_STMT, &e.to_wire_bytes());
    }
    ct_s.absorb(tr, LABEL_STMT);
    ct_new.absorb(tr, LABEL_STMT);
    ct_amount.absorb(tr, LABEL_STMT);
}

/// The relation of one transfer over the witness layout of [`TransferParams`]: `3k + 3` ring
/// equations batched with uniform `nu` drawn from `tr`, and six coefficient traces.
fn statement<T: WordChannel>(
    params: &TransferParams,
    crs: &TransferCrs,
    pk_s: &PublicKey,
    pk_r: &PublicKey,
    ct_s: &Ciphertext,
    ct_new: &Ciphertext,
    ct_amount: &Ciphertext,
    tr: &mut T,
) -> LnpStatement {
    let k = params.rank;
    let n = params.shape.s_rings;
    let mut draw = |tag: u8, i: usize| sample_uniform71(tr, &[LABEL_NU, &[tag], &(i as u32).to_le_bytes()].concat());
    let nu_key: Vec<Ring71Coeff> = (0..k).map(|i| draw(0, i)).collect();
    let nu_dec = draw(1, 0);
    let nu_u: [Vec<Ring71Coeff>; 2] = [(0..k).map(|i| draw(2, i)).collect(), (0..k).map(|i| draw(3, i)).collect()];
    let nu_w = [draw(4, 0), draw(4, 1)];
    let nu_key_n = ntt_vec(&nu_key);
    let nu_dec_n = nu_dec.to_ntt();
    let d = Fp::new(delta());

    let mut lin = vec![Ring71Ntt::ZERO; n];
    let mut rhs = Ring71Coeff::ZERO;
    // Key: `sum_j A[i][j] sk_j + e_pk_i = b_i`; decryption: `<u_s, sk> + Delta m_s + e_s = w_s`.
    for j in 0..k {
        let col: Vec<Ring71Ntt> = (0..k).map(|i| crs.a[i][j]).collect();
        let c = dot71(&nu_key_n, &col).add(&nu_dec.mul(&ct_s.u[j]));
        lin[params.off_sk() + j] = c.to_ntt();
        lin[params.off_epk() + j] = nu_key_n[j];
        rhs = rhs.add(&nu_key[j].mul(&pk_s.b[j]));
    }
    for b in 0..COUNT_BITS {
        lin[params.off_count() + b] = nu_dec_n.scale_fp(d * Fp::new(1 << b));
    }
    for b in 0..NOISE_BITS {
        lin[params.off_noise() + b] = nu_dec_n.scale_fp(Fp::new(1 << b));
    }
    rhs = rhs.add(&nu_dec.mul(&ct_s.w.add(&ones().scale(Fp::new(1 << (NOISE_BITS - 1))))));
    // The two encryptions: `sum_j A[j][i] rho_j + e_1i = u_i`, `<b, rho> + e_2 + Delta msg = w`.
    let cts = [(ct_new, pk_s, params.off_new()), (ct_amount, pk_r, params.off_v())];
    for (which, (ct, pk, off_msg)) in cts.into_iter().enumerate() {
        let nu_u_n = ntt_vec(&nu_u[which]);
        let nu_w_n = nu_w[which].to_ntt();
        for j in 0..k {
            let c = dot71(&nu_u_n, &crs.a[j]).add(&nu_w[which].mul(&pk.b[j]));
            lin[params.off_rho(which) + j] = c.to_ntt();
            lin[params.off_e1(which) + j] = nu_u_n[j];
            rhs = rhs.add(&nu_u[which][j].mul(&ct.u[j]));
        }
        lin[params.off_e2(which)] = nu_w_n;
        lin[off_msg] = nu_w_n.scale_fp(d);
        rhs = rhs.add(&nu_w[which].mul(&ct.w));
    }

    // Integer equations on coefficients.
    let coef = |ring: usize, i: usize| ring * DEG71 + i;
    let mut traces = Vec::with_capacity(6);
    // `V` and `S'` vanish above bit 64 (they are binary, so a zero sum is enough).
    for off in [params.off_v(), params.off_new()] {
        let mut w = vec![Fp::ZERO; n * DEG71];
        for i in BALANCE_BITS..DEG71 {
            w[coef(off, i)] = Fp::ONE;
        }
        traces.push((w, Fp::ZERO));
    }
    // Halves: `low(m_s) - low(V) - low(S') = 2^32 (c - 1)` and `high(m_s) - high(V) - high(S') + (c - 1) = 0`,
    // `c = sum_l 2^l C_l in [0, 2^(COUNT_BITS + 1))`.
    for half in 0..2usize {
        let mut w = vec![Fp::ZERO; n * DEG71];
        for i in 0..32 {
            let at = 32 * half + i;
            let p2 = Fp::new(1 << i);
            for b in 0..COUNT_BITS {
                w[coef(params.off_count() + b, at)] = p2 * Fp::new(1 << b);
            }
            w[coef(params.off_v(), at)] = Fp::ZERO - p2;
            w[coef(params.off_new(), at)] = Fp::ZERO - p2;
        }
        let scale = if half == 0 { Fp::ZERO - Fp::new(1 << 32) } else { Fp::ONE };
        for l in 0..=COUNT_BITS {
            w[coef(params.off_carry(), l)] = scale * Fp::new(1 << l);
        }
        traces.push((w, scale));
    }
    // V + S' must itself fit 64 bits. The first two halves alone would admit
    // two 64-bit outputs whose sum exceeds the sender's permitted range.
    // V_lo + S'_lo = B_lo + 2^32 carry, V_hi + S'_hi + carry = B_hi.
    for half in 0..2usize {
        let mut w = vec![Fp::ZERO; n * DEG71];
        for i in 0..32 {
            let at = 32 * half + i;
            let p2 = Fp::new(1 << i);
            w[coef(params.off_v(), at)] = p2;
            w[coef(params.off_new(), at)] = p2;
            w[coef(params.off_balance(), at)] = Fp::ZERO - p2;
        }
        w[coef(params.off_carry(), COUNT_BITS + 1)] = if half == 0 { Fp::ZERO - Fp::new(1 << 32) } else { Fp::ONE };
        traces.push((w, Fp::ZERO));
    }
    LnpStatement { lin, rhs, traces }
}

/// Deviations of the prover used by tests of the verifier.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct TransferTamper {
    /// Write the amount with a coefficient `2` in place of a set bit one position up.
    amount_digit_two: bool,
    /// Skip the local 64-bit and sufficient-balance guards.
    skip_balance_check: bool,
}

/// The sender's side of a transfer of `amount` from the balance in `record` to `pk_r`.
#[allow(clippy::too_many_arguments)]
pub fn prove_transfer(
    params: &TransferParams,
    crs: &TransferCrs,
    sk: &SecretKey,
    pk_s: &PublicKey,
    pk_r: &PublicKey,
    record: &Record,
    amount: u64,
    tr: &mut Transcript,
    rng: &mut XofRng,
) -> Result<(Transfer, LnpLiteStats), TransferError> {
    prove_transfer_tampered(params, crs, sk, pk_s, pk_r, record, amount, tr, rng, &TransferTamper::default())
}

#[allow(clippy::too_many_arguments)]
fn prove_transfer_tampered<T: WordChannel + Clone>(
    params: &TransferParams,
    crs: &TransferCrs,
    sk: &SecretKey,
    pk_s: &PublicKey,
    pk_r: &PublicKey,
    record: &Record,
    amount: u64,
    tr: &mut T,
    rng: &mut XofRng,
    tamper: &TransferTamper,
) -> Result<(Transfer, LnpLiteStats), TransferError> {
    let k = params.rank;
    if !crs.matches(params, pk_s) || !crs.matches(params, pk_r) || record.owner != *pk_s || sk.owner != *pk_s {
        return Err(TransferError::Record);
    }
    let record = &record.ct;
    let (m_s, e_s) = decrypt_with_noise(sk, record);
    let half = 1i64 << (NOISE_BITS - 1);
    if m_s.iter().any(|&c| c >= 1 << COUNT_BITS) || e_s.iter().any(|&e| e < -half || e >= half) {
        return Err(TransferError::Record);
    }
    let balance = value_of(&m_s);
    let new_balance = if tamper.skip_balance_check {
        (balance.wrapping_sub(amount as u128)) as u64
    } else {
        if balance > u64::MAX as u128 || amount as u128 > balance {
            return Err(TransferError::Balance);
        }
        (balance - amount as u128) as u64
    };
    let low = |m: &[u64; DEG71]| -> i128 { (0..32).map(|i| (m[i] as i128) << i).sum() };
    let carry = (low(&m_s) - (amount & 0xffff_ffff) as i128 - (new_balance & 0xffff_ffff) as i128) >> 32;
    let c = (carry + 1) as u64;

    let r_new = EncRand { rho: small_vec(rng, k), e1: small_vec(rng, k), e2: small_ring(rng) };
    let r_amt = EncRand { rho: small_vec(rng, k), e1: small_vec(rng, k), e2: small_ring(rng) };
    let mut v_ring = value_ring(amount);
    if tamper.amount_digit_two {
        if let Some(i) = (1..BALANCE_BITS).find(|&i| (amount >> i) & 1 == 1 && (amount >> (i - 1)) & 1 == 0) {
            v_ring.0[i] = Fp::ZERO;
            v_ring.0[i - 1] = Fp::TWO;
        }
    }
    let ct_new = encrypt_with(crs, pk_s, &value_ring(new_balance), &r_new);
    let ct_amount = encrypt_with(crs, pk_r, &v_ring, &r_amt);

    let mut s = Vec::with_capacity(params.shape.s_rings);
    s.extend_from_slice(&sk.s);
    s.extend_from_slice(&sk.e);
    for r in [&r_new, &r_amt] {
        s.extend_from_slice(&r.rho);
        s.extend_from_slice(&r.e1);
        s.push(r.e2);
    }
    for b in 0..NOISE_BITS {
        s.push(bit_ring(|i| ((e_s[i] + half) >> b) & 1 == 1));
    }
    for b in 0..COUNT_BITS {
        s.push(bit_ring(|i| (m_s[i] >> b) & 1 == 1));
    }
    s.push(v_ring);
    s.push(value_ring(new_balance));
    let carry_out = (amount & 0xffff_ffff) + (new_balance & 0xffff_ffff) >= 1 << 32;
    s.push(bit_ring(|l| if l == COUNT_BITS + 1 { carry_out } else { l <= COUNT_BITS && (c >> l) & 1 == 1 }));
    s.push(value_ring(balance as u64));
    debug_assert_eq!(s.len(), params.shape.s_rings);

    absorb_statement(tr, crs, pk_s, pk_r, record, &ct_new, &ct_amount);
    let lnp_tamper = LnpTamper { skip_bounds: *tamper != TransferTamper::default(), ..LnpTamper::default() };
    let (proof, stats) = prove_lnp_lite_tampered(
        &crs.lnp,
        &params.shape,
        tr,
        &s,
        |tr| statement(params, crs, pk_s, pk_r, record, &ct_new, &ct_amount, tr),
        rng,
        &lnp_tamper,
    )
    .map_err(TransferError::Prove)?;
    Ok((Transfer { ct_new, ct_amount, proof }, stats))
}

/// Anyone's check of a transfer against the sender's record.
pub fn verify_transfer(
    params: &TransferParams,
    crs: &TransferCrs,
    pk_s: &PublicKey,
    pk_r: &PublicKey,
    record: &Ciphertext,
    transfer: &Transfer,
    tr: &mut Transcript,
) -> bool {
    let k = params.rank;
    if !crs.matches(params, pk_s)
        || !crs.matches(params, pk_r)
        || record.u.len() != k
        || transfer.ct_new.u.len() != k
        || transfer.ct_amount.u.len() != k
    {
        return false;
    }
    absorb_statement(tr, crs, pk_s, pk_r, record, &transfer.ct_new, &transfer.ct_amount);
    verify_lnp_lite(
        &crs.lnp,
        &params.shape,
        tr,
        |tr| statement(params, crs, pk_s, pk_r, record, &transfer.ct_new, &transfer.ct_amount, tr),
        &transfer.proof,
    )
    .is_ok()
}

/// Read only the amount bound by a successful proof to this recipient and sender state.
/// No decryption, including a noise check, is performed on rejection.
pub fn verify_before_decrypt(
    params: &TransferParams,
    crs: &TransferCrs,
    sender: &Record,
    recipient: &SecretKey,
    transfer: &Transfer,
    tr: &mut Transcript,
) -> Option<u64> {
    if !verify_transfer(params, crs, &sender.owner, &recipient.owner, &sender.ct, transfer, tr) {
        return None;
    }
    u64::try_from(decrypt(recipient, &transfer.ct_amount)).ok()
}

/// Apply a verified transfer: the sender's record becomes the fresh `ct_new`, the receiver's takes
/// one credit. Returns `false`, changing nothing, when the transfer does not verify or the
/// receiver's record is at [`TransferParams::max_credits`].
#[allow(clippy::too_many_arguments)]
pub fn apply_transfer(
    params: &TransferParams,
    crs: &TransferCrs,
    pk_s: &PublicKey,
    pk_r: &PublicKey,
    sender: &mut Record,
    receiver: &mut Record,
    transfer: &Transfer,
    tr: &mut Transcript,
) -> bool {
    if sender.owner != *pk_s
        || receiver.owner != *pk_r
        || receiver.credits >= params.max_credits()
        || !verify_transfer(params, crs, pk_s, pk_r, &sender.ct, transfer, tr)
    {
        return false;
    }
    sender.ct = transfer.ct_new.clone();
    sender.credits = 0;
    receiver.ct = receiver.ct.add(&transfer.ct_amount);
    receiver.credits += 1;
    true
}

impl Transfer {
    /// Bytes of the two ciphertexts and of the proof.
    pub fn wire_bytes(&self, params: &TransferParams) -> (usize, usize) {
        (self.ct_new.wire_bytes() + self.ct_amount.wire_bytes(), self.proof.to_bytes(&params.shape).len())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct World {
        params: TransferParams,
        crs: TransferCrs,
        sk_a: SecretKey,
        pk_a: PublicKey,
        sk_b: SecretKey,
        pk_b: PublicKey,
        rng: XofRng,
    }

    fn world(tier: SecurityTier) -> World {
        let params = TransferParams::new(tier).expect("parameters");
        let crs = TransferCrs::setup(&params, [3u8; 32]);
        let mut rng = XofRng::from_seed([9u8; 32]);
        let (sk_a, pk_a) = keygen(&params, &crs, &mut rng);
        let (sk_b, pk_b) = keygen(&params, &crs, &mut rng);
        World { params, crs, sk_a, pk_a, sk_b, pk_b, rng }
    }

    fn tr() -> Transcript {
        Transcript::new(b"conf-transfer-test")
    }

    #[test]
    fn conf_transfer_parameters_leave_room() {
        for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
            let p = TransferParams::new(tier).expect("parameters");
            assert!(mlwe_hiding_meets_tier(p.rank + 1, 2 * p.rank + 1, 1, tier));
            // Worst case: an owner's fresh record and `max_credits` credits stay in the proved range,
            // which lies inside the decoding radius; counts stay inside their bits.
            let worst = (p.max_credits() as u128 + 1) * p.fresh_noise_bound();
            assert!(worst < 1 << (NOISE_BITS - 1));
            assert!((1u128 << NOISE_BITS) <= delta() as u128);
            assert!((p.max_credits() as u128 + 1) < 1 << COUNT_BITS);
            // The suffix and the independent binary-projection budget in ConfTransferSound.
            let sh = p.shape();
            assert_eq!(sh.cb_rings, (p.off_noise()..sh.s_rings).collect::<Vec<_>>());
            assert_eq!(sh.cb_rings.len(), 41);
            let slots = [p.off_count(), p.off_v(), p.off_new(), p.off_carry(), p.off_balance()];
            assert_eq!(slots.map(|i| i - p.off_noise()), [29, 37, 38, 39, 40]);
            let (internal, packs, t) = if tier == SecurityTier::Standard128 {
                (103, 3, 9_735_572u128)
            } else {
                (49, 2, 6_072_724u128)
            };
            assert_eq!((sh.n_ub + sh.n_wt, sh.n_b, sh.n_e), (internal, internal + 41, packs));
            assert_eq!(2 * sh.zbar_max as u128, t);
            assert!((packs * DEG71 * DEG71) as u128 * t * (t + 1) < P as u128);
            let expected = if tier == SecurityTier::Standard128 {
                (47, 14831, 82, 2447115, 108)
            } else {
                (34, 9837, 69, 1367343, 195)
            };
            assert_eq!((p.rank, p.witness_bound(), p.key_bound(), p.fresh_noise_bound(), p.max_credits()), expected);
            assert!(worst + p.fresh_noise_bound() >= 1 << (NOISE_BITS - 1));
            assert_eq!(delta(), 127 << 38);
            // No wraparound of an integer equation: both halves stay below p.
            assert!(((1u128 << COUNT_BITS) + 2) << 32 < P as u128 / 2);
        }
    }

    #[test]
    fn conf_transfer_moves_value_and_refuses_changes() {
        let mut w = world(SecurityTier::Everyday80);
        let mut a = encrypt(&w.params, &w.crs, &w.pk_a, 1_000_000_007, &mut w.rng);
        let mut b = encrypt(&w.params, &w.crs, &w.pk_b, u64::MAX - 5_000_000_000, &mut w.rng);
        let amount = 123_456_789u64;
        let (t, _) =
            prove_transfer(&w.params, &w.crs, &w.sk_a, &w.pk_a, &w.pk_b, &a, amount, &mut tr(), &mut w.rng).unwrap();
        assert!(verify_transfer(&w.params, &w.crs, &w.pk_a, &w.pk_b, &a.ct, &t, &mut tr()));

        assert_eq!(verify_before_decrypt(&w.params, &w.crs, &a, &w.sk_b, &t, &mut tr()), Some(amount));
        assert_eq!(a.balance(&w.sk_b), None);
        // The same proof against another record, receiver, or pair of ciphertexts.
        let other = encrypt(&w.params, &w.crs, &w.pk_a, 1_000_000_007, &mut w.rng);
        assert!(!verify_transfer(&w.params, &w.crs, &w.pk_a, &w.pk_b, &other.ct, &t, &mut tr()));
        assert!(!verify_transfer(&w.params, &w.crs, &w.pk_a, &w.pk_a, &a.ct, &t, &mut tr()));
        let mut swapped = t.clone();
        swapped.ct_amount = encrypt(&w.params, &w.crs, &w.pk_b, amount + 1, &mut w.rng).ct;
        assert!(!verify_transfer(&w.params, &w.crs, &w.pk_a, &w.pk_b, &a.ct, &swapped, &mut tr()));
        assert_eq!(verify_before_decrypt(&w.params, &w.crs, &a, &w.sk_b, &swapped, &mut tr()), None);
        assert_eq!(verify_before_decrypt(&w.params, &w.crs, &a, &w.sk_a, &t, &mut tr()), None);
        let mut malformed = t.clone();
        malformed.ct_amount.u.pop();
        assert_eq!(verify_before_decrypt(&w.params, &w.crs, &a, &w.sk_b, &malformed, &mut tr()), None);
        let before = (a.clone(), b.clone());
        assert!(!apply_transfer(&w.params, &w.crs, &w.pk_a, &w.pk_b, &mut a, &mut b, &malformed, &mut tr()));
        assert_eq!((&a, &b), (&before.0, &before.1));
        let mut bumped = t.clone();
        bumped.ct_new.w.0[0] += Fp::new(delta());
        assert!(!verify_transfer(&w.params, &w.crs, &w.pk_a, &w.pk_b, &a.ct, &bumped, &mut tr()));

        assert!(apply_transfer(&w.params, &w.crs, &w.pk_a, &w.pk_b, &mut a, &mut b, &t, &mut tr()));
        assert_eq!(decrypt(&w.sk_a, &a.ct), 1_000_000_007 - amount as u128);
        assert_eq!(decrypt(&w.sk_b, &b.ct), (u64::MAX - 5_000_000_000) as u128 + amount as u128);
        assert_eq!((a.credits, b.credits), (0, 1));

        // The receiver spends from a record that holds a credit (counts of 2, a carry).
        let back = (u64::MAX - 5_000_000_000) / 2 + 77;
        let (t2, _) =
            prove_transfer(&w.params, &w.crs, &w.sk_b, &w.pk_b, &w.pk_a, &b, back, &mut tr(), &mut w.rng).unwrap();
        let before = decrypt(&w.sk_b, &b.ct);
        assert!(apply_transfer(&w.params, &w.crs, &w.pk_b, &w.pk_a, &mut b, &mut a, &t2, &mut tr()));
        assert_eq!(decrypt(&w.sk_b, &b.ct), before - back as u128);
        assert_eq!(decrypt(&w.sk_a, &a.ct), 1_000_000_007 - amount as u128 + back as u128);
    }

    #[test]
    fn conf_transfer_has_no_proof_above_the_balance_or_off_the_bits() {
        let mut w = world(SecurityTier::Everyday80);
        let a = encrypt(&w.params, &w.crs, &w.pk_a, 500, &mut w.rng);
        assert_eq!(
            prove_transfer(&w.params, &w.crs, &w.sk_a, &w.pk_a, &w.pk_b, &a, 501, &mut tr(), &mut w.rng).err(),
            Some(TransferError::Balance)
        );
        // A prover that skips its own balance check writes `500 - 501 mod 2^64` as the new balance:
        // the halves no longer add up, and the proof it gets does not verify.
        let over = TransferTamper { skip_balance_check: true, ..TransferTamper::default() };
        if let Ok((t, _)) =
            prove_transfer_tampered(&w.params, &w.crs, &w.sk_a, &w.pk_a, &w.pk_b, &a, 501, &mut tr(), &mut w.rng, &over)
        {
            assert!(!verify_transfer(&w.params, &w.crs, &w.pk_a, &w.pk_b, &a.ct, &t, &mut tr()));
        }
        // An amount written with a coefficient 2 has the same value and satisfies every linear
        // equation; only the bit check stands against it.
        let two = TransferTamper { amount_digit_two: true, ..TransferTamper::default() };
        let (t, _) = prove_transfer_tampered(
            &w.params,
            &w.crs,
            &w.sk_a,
            &w.pk_a,
            &w.pk_b,
            &a,
            0b1010,
            &mut tr(),
            &mut w.rng,
            &two,
        )
        .expect("the prover runs");
        assert!(!verify_transfer(&w.params, &w.crs, &w.pk_a, &w.pk_b, &a.ct, &t, &mut tr()));

        // Control: with the bit rings left unchecked the same deviation is accepted, so it is the
        // bit check that refused it above.
        let loose = TransferParams::build(SecurityTier::Everyday80, w.params.rank, false).unwrap();
        let crs = TransferCrs::setup(&loose, [3u8; 32]);
        let (sk, pk) = keygen(&loose, &crs, &mut w.rng);
        let rec = encrypt(&loose, &crs, &pk, 500, &mut w.rng);
        let (t, _) =
            prove_transfer_tampered(&loose, &crs, &sk, &pk, &w.pk_b, &rec, 0b1010, &mut tr(), &mut w.rng, &two)
                .expect("the prover runs");
        assert!(verify_transfer(&loose, &crs, &pk, &w.pk_b, &rec.ct, &t, &mut tr()));
    }

    #[test]
    fn conf_transfer_checks_input_width_even_when_both_outputs_fit() {
        let mut w = world(SecurityTier::Everyday80);
        let mut a = encrypt(&w.params, &w.crs, &w.pk_a, u64::MAX, &mut w.rng);
        a.ct = a.ct.add(&encrypt(&w.params, &w.crs, &w.pk_a, 1, &mut w.rng).ct);
        a.credits = 1;
        assert_eq!(a.balance(&w.sk_a), Some(1u128 << 64));
        let over = TransferTamper { skip_balance_check: true, ..TransferTamper::default() };
        let (t, _) =
            prove_transfer_tampered(&w.params, &w.crs, &w.sk_a, &w.pk_a, &w.pk_b, &a, 1, &mut tr(), &mut w.rng, &over)
                .expect("exercise the verifier");
        assert!(!verify_transfer(&w.params, &w.crs, &w.pk_a, &w.pk_b, &a.ct, &t, &mut tr()));
    }

    // The one-unit example of ConfTransferSound.inhabited with sampled keys and coins.
    #[test]
    fn conf_transfer_unit_spend() {
        for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
            let mut w = world(tier);
            let p = &w.params;
            let mut a = encrypt(p, &w.crs, &w.pk_a, 1, &mut w.rng);
            let mut b = encrypt(p, &w.crs, &w.pk_b, 0, &mut w.rng);
            let (tx, _) = prove_transfer(p, &w.crs, &w.sk_a, &w.pk_a, &w.pk_b, &a, 1, &mut tr(), &mut w.rng)
                .expect("spend one unit");
            assert!(apply_transfer(p, &w.crs, &w.pk_a, &w.pk_b, &mut a, &mut b, &tx, &mut tr()));
            assert_eq!((a.balance(&w.sk_a), b.balance(&w.sk_b)), (Some(0), Some(1)));
        }
    }

    #[test]
    fn conf_transfer_standard128_amount_boundaries() {
        use std::time::Instant;
        let mut w = world(SecurityTier::Standard128);
        let p = &w.params;
        let a = encrypt(p, &w.crs, &w.pk_a, u64::MAX, &mut w.rng);
        let mut prove = Vec::new();
        let mut verify = Vec::new();
        let mut bytes = Vec::new();
        for v in [0, 1, (1 << 32) - 1, 1 << 32, (1 << 32) + 1, (1 << 63) - 1, 1 << 63, u64::MAX - 1, u64::MAX] {
            let start = Instant::now();
            let (tx, _) = prove_transfer(p, &w.crs, &w.sk_a, &w.pk_a, &w.pk_b, &a, v, &mut tr(), &mut w.rng)
                .expect("amount within the balance");
            prove.push(start.elapsed());
            let wire = tx.proof.to_bytes(p.shape());
            assert_eq!(wire.len(), tx.proof.bytes(p.shape()).total());
            bytes.push(wire.len());
            let proof = LnpLiteProof::from_bytes(p.shape(), &wire).expect("canonical projection encoding");
            assert_eq!(proof, tx.proof);
            let tx = Transfer { proof, ..tx };
            let start = Instant::now();
            assert!(verify_transfer(p, &w.crs, &w.pk_a, &w.pk_b, &a.ct, &tx, &mut tr()));
            verify.push(start.elapsed());
            assert_eq!(decrypt(&w.sk_b, &tx.ct_amount), v as u128);
            assert_eq!(decrypt(&w.sk_a, &tx.ct_new), (u64::MAX - v) as u128);
        }
        prove.sort_unstable();
        verify.sort_unstable();
        bytes.sort_unstable();
        eprintln!(
            "Standard128 ({} threads, nine boundary cases) median prove {:?}, verify {:?}, proof {} bytes",
            dsig_field::par::threads(),
            prove[4],
            verify[4],
            bytes[4]
        );
    }

    #[test]
    fn conf_transfer_full_credit_window_and_replay() {
        for tier in [SecurityTier::Everyday80, SecurityTier::Standard128] {
            let mut w = world(tier);
            let p = &w.params;
            // Exercise the low-word carry and the last admissible receiver write.
            let mut a = encrypt(p, &w.crs, &w.pk_a, 1 << 32, &mut w.rng);
            let mut b = encrypt(p, &w.crs, &w.pk_b, 1, &mut w.rng);
            for i in 1..p.max_credits() {
                b.ct = b.ct.add(&encrypt(p, &w.crs, &w.pk_b, 1, &mut w.rng).ct);
                b.credits = i;
            }
            let (tx, _) =
                prove_transfer(p, &w.crs, &w.sk_a, &w.pk_a, &w.pk_b, &a, 1, &mut tr(), &mut w.rng).expect("one unit");
            let (cts, bytes) = tx.wire_bytes(p);
            eprintln!("{tier:?} proof {bytes} bytes, ciphertexts {cts} bytes");
            assert_eq!(cts, 2 * (p.rank() + 1) * RING71_WIRE_BYTES);
            let wire = tx.proof.to_bytes(p.shape());
            assert_eq!(LnpLiteProof::from_bytes(p.shape(), &wire).as_ref(), Some(&tx.proof));
            assert_eq!(verify_before_decrypt(p, &w.crs, &a, &w.sk_b, &tx, &mut tr()), Some(1));
            let original = a.clone();
            assert!(apply_transfer(p, &w.crs, &w.pk_a, &w.pk_b, &mut a, &mut b, &tx, &mut tr()));
            assert_eq!(a.balance(&w.sk_a), Some((1u128 << 32) - 1));
            assert_eq!(b.balance(&w.sk_b), Some(p.max_credits() as u128 + 1));
            assert_eq!(b.credits(), p.max_credits());
            // Check replay separately from the receiver's cap.
            assert!(!verify_transfer(p, &w.crs, &w.pk_a, &w.pk_b, a.ciphertext(), &tx, &mut tr()));
            let mut copy = original.clone();
            let full = b.clone();
            assert!(!apply_transfer(p, &w.crs, &w.pk_a, &w.pk_b, &mut copy, &mut b, &tx, &mut tr()));
            assert_eq!((copy, b), (original, full));
        }
    }
}
