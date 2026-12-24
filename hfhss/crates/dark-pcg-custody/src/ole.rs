// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pairwise post-quantum RLWE 1-out-of-2 base OT, forward-ratcheted KOS15 OT extension,
//! `B61Ext5` COPEe vector authentication, and `N`-of-`N` `F_p61` Beaver multiplication (`2 <= N <= 64`).
//!
//! # Construction
//!
//! - **Ring & Negacyclic NTT**: `R_q = Z_{P61}[X] / (X^N + 1)` with `N = 2048` (`4096 | (P61 - 1)`).
//!   Both peers coin-toss a common seed via `commit_reveal` and expand uniform `(a, u_0, ..., u_{127})`
//!   in `R_q` so neither party knows a short trapdoor for `u_k`.
//! - **Base OT (`BASE_OTS = 128`)**: Peikert-Vaikuntanathan-Waters / Masny-Rindal 1-out-of-2 OT over
//!   `R_q` with symmetric centered difference secrets/errors in `[-65535, 65535]^N` (`q / sigma ~ 2^46`,
//!   deterministic worst-case decryption noise `< 2^44.1 << P61 / 4 ~ 2^59`). All ephemeral lattice
//!   witnesses are zeroized immediately after setup.
//! - **Forward-Secure OT Extension**: Extends the 128 base OTs to arbitrary-length batches of
//!   61-bit `F_p61` correlations (`Ext5` COPEe MAC shares, elementwise products, and dot products)
//!   chunked at `1,024` elements per frame (`< 3 MB`), ratcheting and zeroizing every base OT seed
//!   after each chunk.
//! - **KOS15 correlation check** (Keller-Orsini-Scholl, CRYPTO 2015, Fig. 7): every extension
//!   carries `KOS_CHECK_ROWS = kappa + s = 128 + 64` extra rows whose choice bits are fresh receiver
//!   randomness. Coefficients `chi_j in GF(2^128)` are the Fiat-Shamir hash of the whole column
//!   message; the receiver sends `x = sum_j x_j chi_j` and `t = sum_j t_j chi_j`, and the sender
//!   accepts only if `sum_j q_j chi_j = t + x * delta` over every row of the matrix, the rows it
//!   later uses included. The sender checks before it hashes a single row, so nothing derived from
//!   `q` leaves it after a failed check. The extra rows mask `x` and are discarded.
//!
//! # What the check does and does not give
//!
//! The sender's view never depends on column `k` of the receiver's message when `delta_k = 0`, so
//! no check can reject a deviation confined to such a column. A receiver that deviates in a set of
//! columns `S` passes exactly when its guess of `delta` on `S` is right (probability `2^-|S|` for
//! a fresh guess) and learns those bits; otherwise the check fails. `delta` is fixed for the life
//! of a realm, so the bound only holds because a failed check is fatal: the caller must destroy
//! the realm ([`crate::erasure_attestation`] does). The KOS15 proof of this leakage bound has a
//! known gap (Roy, CRYPTO 2022, SoftSpokenOT); no attack on these parameters is known.

use std::io;
use std::sync::OnceLock;

use zeroize::{Zeroize, Zeroizing};

use crate::entropy::OsEntropy;
use crate::field::{self, Ext5, P61};
use crate::turboshake::{ds, keccak_p1600_12, TurboShake256};
use crate::erasure_attestation::{AVec, Mesh};
use crate::wire::{R, W};

/// Degree of `R_q = Z_{P61}[X] / (X^RLWE_N + 1)`.
pub const RLWE_N: usize = 2048;
const LOG_N: u32 = 11;
/// Base OTs per directed peer channel (`128`-bit correlation-robust security).
pub const BASE_OTS: usize = 128;
const OT_SEED_BITS: usize = 256;
const FP_BITS: usize = 61;
const CHUNK_ELEMS: usize = 1024;

const TAG_COPEE_EXT5: u64 = 0x4846_4853_434F_5045;
const TAG_MUL2_FP61: u64 = 0x4846_4853_4D55_4C32;
const TAG_DOT2_FP61: u64 = 0x4846_4853_444F_5432;
const TAG_RATCHET: u64 = 0x4846_4853_5254_4348;

/// Extra rows per extension for the KOS15 check: `kappa + s` with `kappa = 128`, `s = 64`.
pub const KOS_CHECK_ROWS: usize = 192;
/// Leading bytes of every receiver-to-sender extension message (bumped with the layout).
const KOS_FRAME_TAG: [u8; 8] = *b"hfKOS15\x01";

/// The sender's KOS15 correlation check rejected the receiver's extension message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KosCheckFailed {
    pub iknp_sender_id: usize,
    pub iknp_receiver_id: usize,
}

impl std::fmt::Display for KosCheckFailed {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "KOS15 correlation check failed (sender {}, receiver {})",
            self.iknp_sender_id, self.iknp_receiver_id
        )
    }
}

impl std::error::Error for KosCheckFailed {}

/// The [`KosCheckFailed`] carried by `err`, if that is what it is.
pub fn kos_check_failure(err: &io::Error) -> Option<KosCheckFailed> {
    err.get_ref()?.downcast_ref::<KosCheckFailed>().copied()
}

/// Unreduced sum of carry-less products in `GF(2)[X]`, reduced once at the end.
/// Bit `i` of a `u128` is the coefficient of `X^i`.
#[derive(Default)]
struct Gf128Acc {
    lo: u128,
    hi: u128,
}

impl Gf128Acc {
    /// Add `secret * public`. Runs in time independent of `secret`.
    #[inline]
    fn add_product(&mut self, secret: u128, public: u128) {
        for i in 0..128 {
            let mask = 0u128.wrapping_sub((public >> i) & 1);
            self.lo ^= (secret << i) & mask;
            self.hi ^= ((secret >> 1) >> (127 - i)) & mask;
        }
    }

    /// Reduce modulo `X^128 + X^7 + X^2 + X + 1`.
    fn reduce(mut self) -> u128 {
        let hi = self.hi;
        let over = (hi >> 127) ^ (hi >> 126) ^ (hi >> 121);
        let out = self.lo ^ hi ^ (hi << 1) ^ (hi << 2) ^ (hi << 7) ^ over ^ (over << 1) ^ (over << 2) ^ (over << 7);
        self.lo.zeroize();
        self.hi.zeroize();
        out
    }
}

fn gf128_mul(secret: u128, public: u128) -> u128 {
    let mut acc = Gf128Acc::default();
    acc.add_product(secret, public);
    acc.reduce()
}

/// Fiat-Shamir stream of KOS15 coefficients, bound to the channel, the extension counter, the row
/// count and every byte of the receiver's column message.
fn kos_chi_stream(
    iknp_sender_id: usize,
    iknp_receiver_id: usize,
    seq: u64,
    rows: usize,
    cols_bytes: &[u8],
) -> TurboShake256 {
    let mut h = TurboShake256::new(ds::CHALLENGE);
    h.absorb(b"hfhss/kos15-chi/v1")
        .absorb_u64(iknp_sender_id as u64)
        .absorb_u64(iknp_receiver_id as u64)
        .absorb_u64(seq)
        .absorb_u64(rows as u64)
        .absorb(cols_bytes);
    h
}

#[inline]
fn next_chi(h: &mut TurboShake256) -> u128 {
    let mut b = [0u8; 16];
    h.squeeze(&mut b);
    u128::from_le_bytes(b)
}

/// Byte length of the receiver's extension message for `n_elems` field elements.
fn kos_u_msg_len(n_elems: usize) -> usize {
    8 + BASE_OTS * (n_elems * FP_BITS + KOS_CHECK_ROWS).div_ceil(64) * 8 + 32
}

fn invalid(msg: &str) -> io::Error {
    io::Error::new(io::ErrorKind::InvalidData, msg.to_string())
}

/// Sample a uniform `< P61` field element directly from OS entropy via rejection sampling.
pub fn sample_fp_os(rng: &mut OsEntropy) -> u64 {
    const MASK61: u64 = (1u64 << 61) - 1;
    let mut buf = Zeroizing::new([0u8; 8]);
    loop {
        rng.fill(&mut *buf);
        let v = u64::from_le_bytes(*buf) & MASK61;
        if v < P61 {
            return v;
        }
    }
}

/// Sample `len` independent uniform `< P61` field elements from OS entropy.
pub fn sample_fps_os(rng: &mut OsEntropy, len: usize) -> Vec<u64> {
    const MASK61: u64 = (1u64 << 61) - 1;
    let mut out = Vec::with_capacity(len);
    let mut buf = Zeroizing::new([0u8; 256]);
    while out.len() < len {
        rng.fill(&mut *buf);
        for chunk in buf.chunks_exact(8) {
            if out.len() == len {
                break;
            }
            let v = u64::from_le_bytes(chunk.try_into().unwrap()) & MASK61;
            if v < P61 {
                out.push(v);
            }
        }
    }
    out
}

/// Sample a uniform `B61Ext5` element directly from OS entropy (`p61^5 > 2^304`).
pub fn sample_ext5_os(rng: &mut OsEntropy) -> Ext5 {
    let v = Zeroizing::new(sample_fps_os(rng, 5));
    Ext5::from_raw_u64s([v[0], v[1], v[2], v[3], v[4]]).expect("canonical sample_fps_os")
}

struct NttTables {
    psi_pows: [u64; RLWE_N],
    psi_inv_pows_n_inv: [u64; RLWE_N],
    omega_pows: [u64; RLWE_N],
    omega_inv_pows: [u64; RLWE_N],
}

fn ntt_tables() -> &'static NttTables {
    static TABLES: OnceLock<NttTables> = OnceLock::new();
    TABLES.get_or_init(|| {
        let psi = field::pow(3, (P61 - 1) / (2 * RLWE_N as u64));
        assert_eq!(field::pow(psi, RLWE_N as u64), P61 - 1, "psi^N must equal -1 mod P61");
        let omega = field::mul(psi, psi);
        let psi_inv = field::inv(psi);
        let omega_inv = field::inv(omega);
        let n_inv = field::inv(RLWE_N as u64);

        let mut psi_pows = [0u64; RLWE_N];
        let mut psi_inv_pows_n_inv = [0u64; RLWE_N];
        let mut omega_pows = [0u64; RLWE_N];
        let mut omega_inv_pows = [0u64; RLWE_N];

        let mut p = 1u64;
        let mut pi = n_inv;
        let mut w = 1u64;
        let mut wi = 1u64;
        for i in 0..RLWE_N {
            psi_pows[i] = p;
            psi_inv_pows_n_inv[i] = pi;
            omega_pows[i] = w;
            omega_inv_pows[i] = wi;
            p = field::mul(p, psi);
            pi = field::mul(pi, psi_inv);
            w = field::mul(w, omega);
            wi = field::mul(wi, omega_inv);
        }
        NttTables { psi_pows, psi_inv_pows_n_inv, omega_pows, omega_inv_pows }
    })
}

#[inline]
fn bit_reverse_permute(a: &mut [u64; RLWE_N]) {
    for i in 0..RLWE_N {
        let j = i.reverse_bits() >> (usize::BITS - LOG_N);
        if i < j {
            a.swap(i, j);
        }
    }
}

/// Forward negacyclic NTT over `R_q = Z_{P61}[X] / (X^2048 + 1)`.
pub fn ntt(a: &mut [u64; RLWE_N]) {
    let tab = ntt_tables();
    for (x, &tw) in a.iter_mut().zip(&tab.psi_pows) {
        *x = field::mul(*x, tw);
    }
    bit_reverse_permute(a);
    let mut len = 2;
    while len <= RLWE_N {
        let half = len / 2;
        let step = RLWE_N / len;
        for start in (0..RLWE_N).step_by(len) {
            for j in 0..half {
                let u = a[start + j];
                let v = field::mul(a[start + j + half], tab.omega_pows[j * step]);
                a[start + j] = field::add(u, v);
                a[start + j + half] = field::sub(u, v);
            }
        }
        len <<= 1;
    }
}

/// Inverse negacyclic NTT over `R_q = Z_{P61}[X] / (X^2048 + 1)`.
pub fn intt(a: &mut [u64; RLWE_N]) {
    let tab = ntt_tables();
    bit_reverse_permute(a);
    let mut len = 2;
    while len <= RLWE_N {
        let half = len / 2;
        let step = RLWE_N / len;
        for start in (0..RLWE_N).step_by(len) {
            for j in 0..half {
                let u = a[start + j];
                let v = field::mul(a[start + j + half], tab.omega_inv_pows[j * step]);
                a[start + j] = field::add(u, v);
                a[start + j + half] = field::sub(u, v);
            }
        }
        len <<= 1;
    }
    for (x, &tw) in a.iter_mut().zip(&tab.psi_inv_pows_n_inv) {
        *x = field::mul(*x, tw);
    }
}

/// Sample centered triangular polynomial in `[-65535, 65535]^RLWE_N` from OS entropy.
fn sample_short_poly(rng: &mut OsEntropy) -> Zeroizing<[u64; RLWE_N]> {
    let mut raw = Zeroizing::new(vec![0u8; RLWE_N * 4]);
    rng.fill(&mut raw);
    let mut poly = Zeroizing::new([0u64; RLWE_N]);
    for (i, chunk) in raw.chunks_exact(4).enumerate() {
        let lo = u16::from_le_bytes([chunk[0], chunk[1]]) as i64;
        let hi = u16::from_le_bytes([chunk[2], chunk[3]]) as i64;
        poly[i] = field::from_i64(lo - hi);
    }
    poly
}

fn expand_rlwe_crs(
    crs_seed: &[u8; 32],
    iknp_sender_id: usize,
    iknp_receiver_id: usize,
) -> ([u64; RLWE_N], Vec<[u64; RLWE_N]>) {
    let mut xof = TurboShake256::new(ds::PUBLIC_A);
    xof.absorb(b"hfhss/rlwe-ot-crs/v1")
        .absorb(crs_seed)
        .absorb_u64(iknp_sender_id as u64)
        .absorb_u64(iknp_receiver_id as u64);
    let mut a_ntt = [0u64; RLWE_N];
    for x in &mut a_ntt {
        *x = field::sample(&mut xof);
    }
    let mut u_ntts = Vec::with_capacity(BASE_OTS);
    for _ in 0..BASE_OTS {
        let mut u = [0u64; RLWE_N];
        for x in &mut u {
            *x = field::sample(&mut xof);
        }
        u_ntts.push(u);
    }
    (a_ntt, u_ntts)
}

fn derive_base_ot_seed(
    tr_hash: &[u8; 32],
    iknp_sender_id: usize,
    iknp_receiver_id: usize,
    ot_idx: usize,
    branch: u8,
    raw_msg: &[u8; 32],
) -> [u8; 32] {
    let mut h = TurboShake256::new(ds::MAC_KEY);
    h.absorb(b"hfhss/rlwe-ot-key/v1")
        .absorb(tr_hash)
        .absorb_u64(iknp_sender_id as u64)
        .absorb_u64(iknp_receiver_id as u64)
        .absorb_u64(ot_idx as u64)
        .absorb(&[branch])
        .absorb(raw_msg);
    h.digest32()
}

fn hash_bytes(data: &[u8]) -> [u8; 32] {
    let mut h = TurboShake256::new(ds::COMMIT);
    h.absorb(b"hfhss/rlwe-ot-tr/v1").absorb(data);
    h.digest32()
}

pub(crate) struct BaseReceiverPending {
    delta_bits: Zeroizing<[u8; BASE_OTS]>,
    r_ntts: Vec<Zeroizing<[u64; RLWE_N]>>,
    pk0_hash: [u8; 32],
}

fn sample_short_poly_xof(xof: &mut TurboShake256) -> Zeroizing<[u64; RLWE_N]> {
    let mut raw = Zeroizing::new(vec![0u8; RLWE_N * 4]);
    xof.squeeze(&mut raw);
    let mut poly = Zeroizing::new([0u64; RLWE_N]);
    for (i, chunk) in raw.chunks_exact(4).enumerate() {
        let lo = u16::from_le_bytes([chunk[0], chunk[1]]) as i64;
        let hi = u16::from_le_bytes([chunk[2], chunk[3]]) as i64;
        poly[i] = field::from_i64(lo - hi);
    }
    poly
}

pub(crate) fn base_ot_receiver_round1_xof(
    xof: &mut TurboShake256,
    crs_seed: &[u8; 32],
    iknp_sender_id: usize,
    iknp_receiver_id: usize,
) -> (BaseReceiverPending, Vec<u8>) {
    let (a_ntt, u_ntts) = expand_rlwe_crs(crs_seed, iknp_sender_id, iknp_receiver_id);
    let mut rand_bytes = Zeroizing::new([0u8; BASE_OTS / 8]);
    xof.squeeze(&mut *rand_bytes);
    let mut delta_bits = Zeroizing::new([0u8; BASE_OTS]);
    for k in 0..BASE_OTS {
        delta_bits[k] = (rand_bytes[k / 8] >> (k % 8)) & 1;
    }

    let mut r_ntts = Vec::with_capacity(BASE_OTS);
    let mut msg = Vec::with_capacity(BASE_OTS * RLWE_N * 8);
    for k in 0..BASE_OTS {
        let mut r_k = sample_short_poly_xof(xof);
        let mut e_k = sample_short_poly_xof(xof);
        ntt(&mut r_k);
        ntt(&mut e_k);
        for i in 0..RLWE_N {
            let y_i = field::add(field::mul(a_ntt[i], r_k[i]), e_k[i]);
            let pk0_i = if delta_bits[k] == 0 { y_i } else { field::sub(u_ntts[k][i], y_i) };
            msg.extend_from_slice(&pk0_i.to_le_bytes());
        }
        r_ntts.push(r_k);
    }
    let pk0_hash = hash_bytes(&msg);
    (BaseReceiverPending { delta_bits, r_ntts, pk0_hash }, msg)
}

pub(crate) fn base_ot_sender_round2_xof(
    xof: &mut TurboShake256,
    crs_seed: &[u8; 32],
    iknp_sender_id: usize,
    iknp_receiver_id: usize,
    pk0_msg: &[u8],
) -> io::Result<(IknpReceiver, Vec<u8>)> {
    if pk0_msg.len() != BASE_OTS * RLWE_N * 8 {
        return Err(invalid("invalid RLWE OT pk0 message length"));
    }
    let pk0_words = field::decode_fps(pk0_msg)?;
    let pk0_hash = hash_bytes(pk0_msg);
    let (a_ntt, u_ntts) = expand_rlwe_crs(crs_seed, iknp_sender_id, iknp_receiver_id);

    let mut seeds = Zeroizing::new([[[0u8; 32]; 2]; BASE_OTS]);
    let mut ct_msg = Vec::with_capacity(BASE_OTS * 2 * (RLWE_N + OT_SEED_BITS) * 8);
    let half_q = P61 / 2;

    for k in 0..BASE_OTS {
        let pk0_ntt = &pk0_words[k * RLWE_N..(k + 1) * RLWE_N];
        let mut pk1_ntt = [0u64; RLWE_N];
        for i in 0..RLWE_N {
            pk1_ntt[i] = field::sub(u_ntts[k][i], pk0_ntt[i]);
        }
        for branch in 0..2usize {
            let pk_ntt = if branch == 0 { pk0_ntt } else { &pk1_ntt[..] };
            let mut raw_m = Zeroizing::new([0u8; 32]);
            xof.squeeze(&mut *raw_m);
            seeds[k][branch] = derive_base_ot_seed(&pk0_hash, iknp_sender_id, iknp_receiver_id, k, branch as u8, &raw_m);

            let mut s = sample_short_poly_xof(xof);
            let mut e1 = sample_short_poly_xof(xof);
            let e2 = sample_short_poly_xof(xof);
            ntt(&mut s);
            ntt(&mut e1);

            let mut prod = Zeroizing::new([0u64; RLWE_N]);
            for i in 0..RLWE_N {
                let c1_i = field::add(field::mul(a_ntt[i], s[i]), e1[i]);
                ct_msg.extend_from_slice(&c1_i.to_le_bytes());
                prod[i] = field::mul(pk_ntt[i], s[i]);
            }
            intt(&mut prod);
            for bit_idx in 0..OT_SEED_BITS {
                let bit = (raw_m[bit_idx / 8] >> (bit_idx % 8)) & 1;
                let m_scaled = if bit == 1 { half_q } else { 0 };
                let c2_i = field::add(field::add(prod[bit_idx], e2[bit_idx]), m_scaled);
                ct_msg.extend_from_slice(&c2_i.to_le_bytes());
            }
        }
    }

    Ok((
        IknpReceiver {
            seeds,
            seq: 0,
            iknp_sender_id,
            iknp_receiver_id,
            pending_rows: Vec::new(),
            pending_bits: Vec::new(),
            fault_columns: 0,
        },
        ct_msg,
    ))
}

pub(crate) fn base_ot_receiver_finish_pub(
    pending: BaseReceiverPending,
    iknp_sender_id: usize,
    iknp_receiver_id: usize,
    ct_msg: &[u8],
) -> io::Result<IknpSender> {
    base_ot_receiver_finish(pending, iknp_sender_id, iknp_receiver_id, ct_msg)
}

fn base_ot_receiver_round1(
    rng: &mut OsEntropy,
    crs_seed: &[u8; 32],
    iknp_sender_id: usize,
    iknp_receiver_id: usize,
) -> (BaseReceiverPending, Vec<u8>) {
    let (a_ntt, u_ntts) = expand_rlwe_crs(crs_seed, iknp_sender_id, iknp_receiver_id);
    let mut rand_bytes = Zeroizing::new([0u8; BASE_OTS / 8]);
    rng.fill(&mut *rand_bytes);
    let mut delta_bits = Zeroizing::new([0u8; BASE_OTS]);
    for k in 0..BASE_OTS {
        delta_bits[k] = (rand_bytes[k / 8] >> (k % 8)) & 1;
    }

    let mut r_ntts = Vec::with_capacity(BASE_OTS);
    let mut msg = Vec::with_capacity(BASE_OTS * RLWE_N * 8);
    for k in 0..BASE_OTS {
        let mut r_k = sample_short_poly(rng);
        let mut e_k = sample_short_poly(rng);
        ntt(&mut r_k);
        ntt(&mut e_k);
        for i in 0..RLWE_N {
            let y_i = field::add(field::mul(a_ntt[i], r_k[i]), e_k[i]);
            let pk0_i = if delta_bits[k] == 0 { y_i } else { field::sub(u_ntts[k][i], y_i) };
            msg.extend_from_slice(&pk0_i.to_le_bytes());
        }
        r_ntts.push(r_k);
    }
    let pk0_hash = hash_bytes(&msg);
    (BaseReceiverPending { delta_bits, r_ntts, pk0_hash }, msg)
}

fn base_ot_sender_round2(
    rng: &mut OsEntropy,
    crs_seed: &[u8; 32],
    iknp_sender_id: usize,
    iknp_receiver_id: usize,
    pk0_msg: &[u8],
) -> io::Result<(IknpReceiver, Vec<u8>)> {
    if pk0_msg.len() != BASE_OTS * RLWE_N * 8 {
        return Err(invalid("invalid RLWE OT pk0 message length"));
    }
    let pk0_words = field::decode_fps(pk0_msg)?;
    let pk0_hash = hash_bytes(pk0_msg);
    let (a_ntt, u_ntts) = expand_rlwe_crs(crs_seed, iknp_sender_id, iknp_receiver_id);

    let mut seeds = Zeroizing::new([[[0u8; 32]; 2]; BASE_OTS]);
    let mut ct_msg = Vec::with_capacity(BASE_OTS * 2 * (RLWE_N + OT_SEED_BITS) * 8);
    let half_q = P61 / 2;

    for k in 0..BASE_OTS {
        let pk0_ntt = &pk0_words[k * RLWE_N..(k + 1) * RLWE_N];
        let mut pk1_ntt = [0u64; RLWE_N];
        for i in 0..RLWE_N {
            pk1_ntt[i] = field::sub(u_ntts[k][i], pk0_ntt[i]);
        }
        for branch in 0..2usize {
            let pk_ntt = if branch == 0 { pk0_ntt } else { &pk1_ntt[..] };
            let raw_m = Zeroizing::new(rng.seed32());
            seeds[k][branch] = derive_base_ot_seed(&pk0_hash, iknp_sender_id, iknp_receiver_id, k, branch as u8, &raw_m);

            let mut s = sample_short_poly(rng);
            let mut e1 = sample_short_poly(rng);
            let e2 = sample_short_poly(rng);
            ntt(&mut s);
            ntt(&mut e1);

            let mut prod = Zeroizing::new([0u64; RLWE_N]);
            for i in 0..RLWE_N {
                let c1_i = field::add(field::mul(a_ntt[i], s[i]), e1[i]);
                ct_msg.extend_from_slice(&c1_i.to_le_bytes());
                prod[i] = field::mul(pk_ntt[i], s[i]);
            }
            intt(&mut prod);
            for bit_idx in 0..OT_SEED_BITS {
                let bit = (raw_m[bit_idx / 8] >> (bit_idx % 8)) & 1;
                let m_scaled = if bit == 1 { half_q } else { 0 };
                let c2_i = field::add(field::add(prod[bit_idx], e2[bit_idx]), m_scaled);
                ct_msg.extend_from_slice(&c2_i.to_le_bytes());
            }
        }
    }

    Ok((
        IknpReceiver {
            seeds,
            seq: 0,
            iknp_sender_id,
            iknp_receiver_id,
            pending_rows: Vec::new(),
            pending_bits: Vec::new(),
            fault_columns: 0,
        },
        ct_msg,
    ))
}

fn base_ot_receiver_finish(
    pending: BaseReceiverPending,
    iknp_sender_id: usize,
    iknp_receiver_id: usize,
    ct_msg: &[u8],
) -> io::Result<IknpSender> {
    let branch_words = RLWE_N + OT_SEED_BITS;
    let ot_words = 2 * branch_words;
    if ct_msg.len() != BASE_OTS * ot_words * 8 {
        return Err(invalid("invalid RLWE OT ciphertext length"));
    }
    let all_words = field::decode_fps(ct_msg)?;

    let mut delta = 0u128;
    let mut seeds = Zeroizing::new([[0u8; 32]; BASE_OTS]);
    let quarter_q = P61 / 4;

    for k in 0..BASE_OTS {
        let b = pending.delta_bits[k] as usize;
        if b == 1 {
            delta |= 1u128 << k;
        }
        let base = k * ot_words + b * branch_words;
        let c1_ntt = &all_words[base..base + RLWE_N];
        let c2 = &all_words[base + RLWE_N..base + branch_words];

        let mut z = Zeroizing::new([0u64; RLWE_N]);
        for i in 0..RLWE_N {
            z[i] = field::mul(c1_ntt[i], pending.r_ntts[k][i]);
        }
        intt(&mut z);

        let mut raw_m = Zeroizing::new([0u8; 32]);
        for bit_idx in 0..OT_SEED_BITS {
            let diff = field::sub(c2[bit_idx], z[bit_idx]);
            if field::to_centered(diff).unsigned_abs() > quarter_q {
                raw_m[bit_idx / 8] |= 1u8 << (bit_idx % 8);
            }
        }
        seeds[k] = derive_base_ot_seed(&pending.pk0_hash, iknp_sender_id, iknp_receiver_id, k, b as u8, &raw_m);
    }

    Ok(IknpSender { delta, seeds, seq: 0, iknp_sender_id, iknp_receiver_id })
}

/// Branchless 64x64 bit-matrix transpose: bit `col` of `m[row]` <- bit `row` of `m_in[col]`.
#[inline]
fn transpose_64x64(m: &mut [u64; 64]) {
    const MASKS: [u64; 6] = [
        0x5555_5555_5555_5555,
        0x3333_3333_3333_3333,
        0x0F0F_0F0F_0F0F_0F0F,
        0x00FF_00FF_00FF_00FF,
        0x0000_FFFF_0000_FFFF,
        0x0000_0000_FFFF_FFFF,
    ];
    for stage in 0..6 {
        let step = 1usize << stage;
        let shift = step as u32;
        let mask_lo = MASKS[stage];
        let mask_hi = !mask_lo;
        for base in (0..64).step_by(2 * step) {
            for j in 0..step {
                let a = m[base + j];
                let b = m[base + j + step];
                m[base + j] = (a & mask_lo) | ((b & mask_lo) << shift);
                m[base + j + step] = ((a & mask_hi) >> shift) | (b & mask_hi);
            }
        }
    }
}

/// Transpose 128 column streams (`n_blocks64` u64s per column) into `m_bits` 128-bit rows.
fn transpose_columns_to_rows(cols: &[Zeroizing<Vec<u64>>; BASE_OTS], m_bits: usize) -> Zeroizing<Vec<u128>> {
    let n_blocks = m_bits.div_ceil(64);
    let mut rows = Zeroizing::new(vec![0u128; m_bits]);
    for blk in 0..n_blocks {
        let mut lo = Zeroizing::new([0u64; 64]);
        let mut hi = Zeroizing::new([0u64; 64]);
        for c in 0..64 {
            lo[c] = cols[c][blk];
            hi[c] = cols[64 + c][blk];
        }
        transpose_64x64(&mut lo);
        transpose_64x64(&mut hi);
        let limit = (m_bits - blk * 64).min(64);
        for r in 0..limit {
            rows[blk * 64 + r] = (lo[r] as u128) | ((hi[r] as u128) << 64);
        }
    }
    rows
}

fn expand_prg_u64s(
    seed: &[u8; 32],
    iknp_sender_id: usize,
    iknp_receiver_id: usize,
    seq: u64,
    col: usize,
    n_words: usize,
) -> Zeroizing<Vec<u64>> {
    let mut h = TurboShake256::new(ds::GGM_PRG);
    h.absorb(b"hfhss/iknp-col/v1")
        .absorb(seed)
        .absorb_u64(iknp_sender_id as u64)
        .absorb_u64(iknp_receiver_id as u64)
        .absorb_u64(seq)
        .absorb_u64(col as u64);
    let mut raw = Zeroizing::new(vec![0u8; n_words * 8]);
    h.squeeze(&mut raw);
    let mut out = Zeroizing::new(Vec::with_capacity(n_words));
    for chunk in raw.chunks_exact(8) {
        out.push(u64::from_le_bytes(chunk.try_into().unwrap()));
    }
    out
}

#[inline]
fn ratchet_seed(seed: &mut [u8; 32], meta: u64, col: usize, branch: u8) {
    let mut st = [0u64; 25];
    st[0] = TAG_RATCHET;
    st[1] = meta;
    st[2] = ((col as u64) << 8) | (branch as u64);
    for i in 0..4 {
        st[3 + i] = u64::from_le_bytes(seed[8 * i..8 * i + 8].try_into().unwrap());
    }
    st[7] = 0x1F;
    st[16] = 0x8000_0000_0000_0000;
    seed.zeroize();
    keccak_p1600_12(&mut st);
    for i in 0..4 {
        seed[8 * i..8 * i + 8].copy_from_slice(&st[i].to_le_bytes());
    }
    st.zeroize();
}

#[inline(always)]
fn cr_hash_fps<const K: usize>(tag: u64, meta: u64, idx: u64, block: u128) -> [u64; K] {
    const MASK61: u64 = (1u64 << 61) - 1;
    let mut st = [0u64; 25];
    st[0] = tag;
    st[1] = meta;
    st[2] = idx;
    st[3] = block as u64;
    st[4] = (block >> 64) as u64;
    st[5] = 0x1F;
    st[16] = 0x8000_0000_0000_0000;
    keccak_p1600_12(&mut st);
    let mut out = [0u64; K];
    let mut found = 0;
    let mut pos = 0;
    loop {
        while pos < 17 && found < K {
            let v = st[pos] & MASK61;
            pos += 1;
            if v < P61 {
                out[found] = v;
                found += 1;
            }
        }
        if found == K {
            return out;
        }
        keccak_p1600_12(&mut st);
        pos = 0;
    }
}

#[inline]
fn meta_word(sender_id: usize, receiver_id: usize, seq: u64) -> u64 {
    ((sender_id as u64) << 56) | ((receiver_id as u64) << 48) | (seq & 0x0000_FFFF_FFFF_FFFF)
}

/// Persistent (forward-ratcheted) OT-extension Sender endpoint (`id` sends correlated values, peer chooses bits).
pub struct IknpSender {
    delta: u128,
    seeds: Zeroizing<[[u8; 32]; BASE_OTS]>,
    seq: u64,
    iknp_sender_id: usize,
    iknp_receiver_id: usize,
}

impl Zeroize for IknpSender {
    fn zeroize(&mut self) {
        self.delta.zeroize();
        self.seeds.zeroize();
        self.seq.zeroize();
    }
}

impl Drop for IknpSender {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl IknpSender {
    /// Rebuild the `q` rows for `n_elems` elements and run the KOS15 check over all of them.
    /// Returns only the first `n_elems * FP_BITS` rows; the check rows never leave this function.
    fn expand_rows(&mut self, n_elems: usize, u_msg: &[u8]) -> io::Result<(u64, Zeroizing<Vec<u128>>)> {
        let m_bits = n_elems * FP_BITS;
        let m_ext = m_bits + KOS_CHECK_ROWS;
        let n_blocks = m_ext.div_ceil(64);
        let cols_len = BASE_OTS * n_blocks * 8;
        if u_msg.len() != 8 + cols_len + 32 || u_msg[..8] != KOS_FRAME_TAG {
            return Err(invalid("invalid KOS15 extension message framing"));
        }
        let u_msg = &u_msg[8..];
        let (cols_bytes, tail) = u_msg.split_at(cols_len);
        let x = u128::from_le_bytes(tail[..16].try_into().unwrap());
        let t = u128::from_le_bytes(tail[16..].try_into().unwrap());
        let seq = self.seq;
        self.seq += 1;
        let meta = meta_word(self.iknp_sender_id, self.iknp_receiver_id, seq);

        let cols: [Zeroizing<Vec<u64>>; BASE_OTS] = std::array::from_fn(|col| {
            let mut g = expand_prg_u64s(&self.seeds[col], self.iknp_sender_id, self.iknp_receiver_id, seq, col, n_blocks);
            if ((self.delta >> col) & 1) == 1 {
                let u_slice = &cols_bytes[col * n_blocks * 8..(col + 1) * n_blocks * 8];
                for (w, chunk) in g.iter_mut().zip(u_slice.chunks_exact(8)) {
                    *w ^= u64::from_le_bytes(chunk.try_into().unwrap());
                }
            }
            let delta_b = ((self.delta >> col) & 1) as u8;
            ratchet_seed(&mut self.seeds[col], meta, col, delta_b);
            g
        });

        let mut rows = transpose_columns_to_rows(&cols, m_ext);
        let mut chi = kos_chi_stream(self.iknp_sender_id, self.iknp_receiver_id, seq, m_ext, cols_bytes);
        let mut acc = Gf128Acc::default();
        for &q_row in rows.iter() {
            acc.add_product(q_row, next_chi(&mut chi));
        }
        let mut q = acc.reduce();
        let mut expected = t ^ gf128_mul(self.delta, x);
        let consistent = q == expected;
        q.zeroize();
        expected.zeroize();
        if !consistent {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                KosCheckFailed { iknp_sender_id: self.iknp_sender_id, iknp_receiver_id: self.iknp_receiver_id },
            ));
        }
        rows[m_bits..].zeroize();
        rows.truncate(m_bits);
        Ok((meta, rows))
    }

    /// KOS15-verified arbitrary-bit-count OT-extension sender expansion returning `(meta, delta, q_rows)`.
    /// Each row `idx` satisfies `q_rows[idx] ^ (choice_bit[idx] * delta) == t_rows[idx]`.
    pub(crate) fn expand_raw_bits(
        &mut self,
        m_bits: usize,
        u_msg: &[u8],
    ) -> io::Result<(u64, u128, Zeroizing<Vec<u128>>)> {
        let m_ext = m_bits + KOS_CHECK_ROWS;
        let n_blocks = m_ext.div_ceil(64);
        let cols_len = BASE_OTS * n_blocks * 8;
        if u_msg.len() != 8 + cols_len + 32 || u_msg[..8] != KOS_FRAME_TAG {
            return Err(invalid("invalid KOS15 raw-bit extension framing"));
        }
        let u_body = &u_msg[8..];
        let (cols_bytes, tail) = u_body.split_at(cols_len);
        let x = u128::from_le_bytes(tail[..16].try_into().unwrap());
        let t = u128::from_le_bytes(tail[16..].try_into().unwrap());
        let seq = self.seq;
        self.seq += 1;
        let meta = meta_word(self.iknp_sender_id, self.iknp_receiver_id, seq);

        let cols: [Zeroizing<Vec<u64>>; BASE_OTS] = std::array::from_fn(|col| {
            let mut g = expand_prg_u64s(&self.seeds[col], self.iknp_sender_id, self.iknp_receiver_id, seq, col, n_blocks);
            if ((self.delta >> col) & 1) == 1 {
                let u_slice = &cols_bytes[col * n_blocks * 8..(col + 1) * n_blocks * 8];
                for (w, chunk) in g.iter_mut().zip(u_slice.chunks_exact(8)) {
                    *w ^= u64::from_le_bytes(chunk.try_into().unwrap());
                }
            }
            let delta_b = ((self.delta >> col) & 1) as u8;
            ratchet_seed(&mut self.seeds[col], meta, col, delta_b);
            g
        });

        let mut rows = transpose_columns_to_rows(&cols, m_ext);
        let mut chi = kos_chi_stream(self.iknp_sender_id, self.iknp_receiver_id, seq, m_ext, cols_bytes);
        let mut acc = Gf128Acc::default();
        for &q_row in rows.iter() {
            acc.add_product(q_row, next_chi(&mut chi));
        }
        let mut q = acc.reduce();
        let mut expected = t ^ gf128_mul(self.delta, x);
        let consistent = q == expected;
        q.zeroize();
        expected.zeroize();
        if !consistent {
            return Err(io::Error::new(
                io::ErrorKind::InvalidData,
                KosCheckFailed { iknp_sender_id: self.iknp_sender_id, iknp_receiver_id: self.iknp_receiver_id },
            ));
        }
        rows[m_bits..].zeroize();
        rows.truncate(m_bits);
        Ok((meta, self.delta, rows))
    }

    fn copee_send(&mut self, alpha_i: Ext5, n_elems: usize, u_msg: &[u8]) -> io::Result<(Vec<Ext5>, Vec<u8>)> {
        let (meta, q_rows) = self.expand_rows(n_elems, u_msg)?;
        let delta = self.delta;
        let mut alpha_pows = [Ext5::ZERO; FP_BITS];
        for r in 0..FP_BITS {
            alpha_pows[r] = alpha_i.mul_base_u64(1u64 << r);
        }

        let mut s_shares = vec![Ext5::ZERO; n_elems];
        let mut tau_msg = Vec::with_capacity(n_elems * FP_BITS * 40);
        for l in 0..n_elems {
            let mut s_acc = Ext5::ZERO;
            for r in 0..FP_BITS {
                let idx = l * FP_BITS + r;
                let q_row = q_rows[idx];
                let q0 = Ext5::from_raw_u64s(cr_hash_fps::<5>(TAG_COPEE_EXT5, meta, idx as u64, q_row))
                    .expect("canonical cr_hash_fps");
                let q1 = Ext5::from_raw_u64s(cr_hash_fps::<5>(TAG_COPEE_EXT5, meta, idx as u64, q_row ^ delta))
                    .expect("canonical cr_hash_fps");
                s_acc -= q0;
                let tau = (q0 - q1) + alpha_pows[r];
                tau_msg.extend_from_slice(&tau.to_bytes());
            }
            s_shares[l] = s_acc;
        }
        Ok((s_shares, tau_msg))
    }

    fn mul2_send(
        &mut self,
        x1: &[u64],
        x2: &[u64],
        u_msg: &[u8],
    ) -> io::Result<(Vec<u64>, Vec<u64>, Vec<u8>)> {
        let n_elems = x1.len();
        debug_assert_eq!(x2.len(), n_elems);
        let (meta, q_rows) = self.expand_rows(n_elems, u_msg)?;
        let delta = self.delta;

        let mut s1 = vec![0u64; n_elems];
        let mut s2 = vec![0u64; n_elems];
        let mut tau_msg = Vec::with_capacity(n_elems * FP_BITS * 16);
        for l in 0..n_elems {
            let (mut a1, mut a2) = (0u64, 0u64);
            let (v1, v2) = (x1[l], x2[l]);
            for r in 0..FP_BITS {
                let idx = l * FP_BITS + r;
                let q_row = q_rows[idx];
                let q0 = cr_hash_fps::<2>(TAG_MUL2_FP61, meta, idx as u64, q_row);
                let q1 = cr_hash_fps::<2>(TAG_MUL2_FP61, meta, idx as u64, q_row ^ delta);
                a1 = field::sub(a1, q0[0]);
                a2 = field::sub(a2, q0[1]);
                let w = 1u64 << r;
                let t1 = field::add(field::sub(q0[0], q1[0]), field::mul(v1, w));
                let t2 = field::add(field::sub(q0[1], q1[1]), field::mul(v2, w));
                tau_msg.extend_from_slice(&t1.to_le_bytes());
                tau_msg.extend_from_slice(&t2.to_le_bytes());
            }
            s1[l] = a1;
            s2[l] = a2;
        }
        Ok((s1, s2, tau_msg))
    }

    fn dot2_send(&mut self, x1: &[u64], x2: &[u64], u_msg: &[u8]) -> io::Result<(u64, u64, Vec<u8>)> {
        let n_elems = x1.len();
        debug_assert_eq!(x2.len(), n_elems);
        let (meta, q_rows) = self.expand_rows(n_elems, u_msg)?;
        let delta = self.delta;

        let mut s1 = 0u64;
        let mut s2 = 0u64;
        let mut tau_msg = Vec::with_capacity(n_elems * FP_BITS * 16);
        for l in 0..n_elems {
            let (v1, v2) = (x1[l], x2[l]);
            for r in 0..FP_BITS {
                let idx = l * FP_BITS + r;
                let q_row = q_rows[idx];
                let q0 = cr_hash_fps::<2>(TAG_DOT2_FP61, meta, idx as u64, q_row);
                let q1 = cr_hash_fps::<2>(TAG_DOT2_FP61, meta, idx as u64, q_row ^ delta);
                s1 = field::sub(s1, q0[0]);
                s2 = field::sub(s2, q0[1]);
                let w = 1u64 << r;
                let t1 = field::add(field::sub(q0[0], q1[0]), field::mul(v1, w));
                let t2 = field::add(field::sub(q0[1], q1[1]), field::mul(v2, w));
                tau_msg.extend_from_slice(&t1.to_le_bytes());
                tau_msg.extend_from_slice(&t2.to_le_bytes());
            }
        }
        Ok((s1, s2, tau_msg))
    }
}

/// Persistent (forward-ratcheted) OT-extension Receiver endpoint (`id` chooses bits of its `F_p61` shares).
pub struct IknpReceiver {
    seeds: Zeroizing<[[[u8; 32]; 2]; BASE_OTS]>,
    seq: u64,
    iknp_sender_id: usize,
    iknp_receiver_id: usize,
    pending_rows: Vec<u128>,
    pending_bits: Vec<u8>,
    /// Adversarial-test deviation, see [`PeerOleMesh::inject_inconsistent_choice_columns`].
    fault_columns: u128,
}

impl Zeroize for IknpReceiver {
    fn zeroize(&mut self) {
        self.seeds.zeroize();
        self.seq.zeroize();
        self.pending_rows.zeroize();
        self.pending_bits.zeroize();
    }
}

impl Drop for IknpReceiver {
    fn drop(&mut self) {
        self.zeroize();
    }
}

impl IknpReceiver {
    /// Build the extension message `tag || u columns || x || t` for the bits of `vals`, followed
    /// by `KOS_CHECK_ROWS` uniformly random choice bits that mask `x`.
    fn prepare_choice(&mut self, rng: &mut OsEntropy, vals: &[u64]) -> (u64, Vec<u8>) {
        let n_elems = vals.len();
        let m_bits = n_elems * FP_BITS;
        let m_ext = m_bits + KOS_CHECK_ROWS;
        let n_blocks = m_ext.div_ceil(64);

        let mut b_words = Zeroizing::new(vec![0u64; n_blocks]);
        let mut mask_bits = Zeroizing::new([0u8; KOS_CHECK_ROWS / 8]);
        rng.fill(&mut *mask_bits);
        for k in 0..KOS_CHECK_ROWS {
            let idx = m_bits + k;
            b_words[idx / 64] |= (((mask_bits[k / 8] >> (k % 8)) & 1) as u64) << (idx % 64);
        }
        self.pending_bits.zeroize();
        self.pending_bits.resize(m_bits, 0);
        for (l, &val) in vals.iter().enumerate() {
            debug_assert!(val < P61);
            for r in 0..FP_BITS {
                let idx = l * FP_BITS + r;
                let bit = ((val >> r) & 1) as u8;
                self.pending_bits[idx] = bit;
                if bit == 1 {
                    b_words[idx / 64] |= 1u64 << (idx % 64);
                }
            }
        }

        let seq = self.seq;
        self.seq += 1;
        let meta = meta_word(self.iknp_sender_id, self.iknp_receiver_id, seq);

        let cols_len = BASE_OTS * n_blocks * 8;
        let mut u_msg = Vec::with_capacity(8 + cols_len + 32);
        u_msg.extend_from_slice(&KOS_FRAME_TAG);
        let t_cols: [Zeroizing<Vec<u64>>; BASE_OTS] = std::array::from_fn(|col| {
            let t0 = expand_prg_u64s(&self.seeds[col][0], self.iknp_sender_id, self.iknp_receiver_id, seq, col, n_blocks);
            let t1 = expand_prg_u64s(&self.seeds[col][1], self.iknp_sender_id, self.iknp_receiver_id, seq, col, n_blocks);
            for w in 0..n_blocks {
                let u_w = t0[w] ^ t1[w] ^ b_words[w];
                u_msg.extend_from_slice(&u_w.to_le_bytes());
            }
            ratchet_seed(&mut self.seeds[col][0], meta, col, 0);
            ratchet_seed(&mut self.seeds[col][1], meta, col, 1);
            t0
        });

        // Test-only deviation: flip row 0 of the selected columns, so the choice bit of that
        // row is no longer the same in every column. Applied before the coefficients are
        // derived, as a real cheating receiver would.
        for col in 0..BASE_OTS {
            if (self.fault_columns >> col) & 1 == 1 {
                u_msg[8 + col * n_blocks * 8] ^= 1;
            }
        }

        let rows = transpose_columns_to_rows(&t_cols, m_ext);
        let mut chi = kos_chi_stream(self.iknp_sender_id, self.iknp_receiver_id, seq, m_ext, &u_msg[8..]);
        let mut acc = Gf128Acc::default();
        let mut x = 0u128;
        for (idx, &t_row) in rows.iter().enumerate() {
            let chi_j = next_chi(&mut chi);
            acc.add_product(t_row, chi_j);
            x ^= chi_j & 0u128.wrapping_sub(((b_words[idx / 64] >> (idx % 64)) & 1) as u128);
        }
        u_msg.extend_from_slice(&x.to_le_bytes());
        u_msg.extend_from_slice(&acc.reduce().to_le_bytes());
        debug_assert_eq!(u_msg.len(), kos_u_msg_len(n_elems));

        self.pending_rows.zeroize();
        self.pending_rows.clear();
        self.pending_rows.extend_from_slice(&rows[..m_bits]);
        (meta, u_msg)
    }

    /// KOS15-checked arbitrary-bit-count OT-extension receiver preparation returning `(meta, u_msg, t_rows)`.
    pub(crate) fn prepare_raw_bits(
        &mut self,
        mask_xof: &mut TurboShake256,
        choice_bits: &[bool],
    ) -> (u64, Vec<u8>, Zeroizing<Vec<u128>>) {
        let m_bits = choice_bits.len();
        let m_ext = m_bits + KOS_CHECK_ROWS;
        let n_blocks = m_ext.div_ceil(64);

        let mut b_words = Zeroizing::new(vec![0u64; n_blocks]);
        let mut mask_bits = Zeroizing::new([0u8; KOS_CHECK_ROWS / 8]);
        mask_xof.squeeze(&mut *mask_bits);
        for k in 0..KOS_CHECK_ROWS {
            let idx = m_bits + k;
            b_words[idx / 64] |= (((mask_bits[k / 8] >> (k % 8)) & 1) as u64) << (idx % 64);
        }
        for (idx, &bit) in choice_bits.iter().enumerate() {
            if bit {
                b_words[idx / 64] |= 1u64 << (idx % 64);
            }
        }

        let seq = self.seq;
        self.seq += 1;
        let meta = meta_word(self.iknp_sender_id, self.iknp_receiver_id, seq);

        let cols_len = BASE_OTS * n_blocks * 8;
        let mut u_msg = Vec::with_capacity(8 + cols_len + 32);
        u_msg.extend_from_slice(&KOS_FRAME_TAG);
        let t_cols: [Zeroizing<Vec<u64>>; BASE_OTS] = std::array::from_fn(|col| {
            let t0 = expand_prg_u64s(&self.seeds[col][0], self.iknp_sender_id, self.iknp_receiver_id, seq, col, n_blocks);
            let t1 = expand_prg_u64s(&self.seeds[col][1], self.iknp_sender_id, self.iknp_receiver_id, seq, col, n_blocks);
            for w in 0..n_blocks {
                let u_w = t0[w] ^ t1[w] ^ b_words[w];
                u_msg.extend_from_slice(&u_w.to_le_bytes());
            }
            ratchet_seed(&mut self.seeds[col][0], meta, col, 0);
            ratchet_seed(&mut self.seeds[col][1], meta, col, 1);
            t0
        });

        let mut rows = transpose_columns_to_rows(&t_cols, m_ext);
        let mut chi = kos_chi_stream(self.iknp_sender_id, self.iknp_receiver_id, seq, m_ext, &u_msg[8..]);
        let mut acc = Gf128Acc::default();
        let mut x = 0u128;
        for (idx, &t_row) in rows.iter().enumerate() {
            let chi_j = next_chi(&mut chi);
            acc.add_product(t_row, chi_j);
            x ^= chi_j & 0u128.wrapping_sub(((b_words[idx / 64] >> (idx % 64)) & 1) as u128);
        }
        u_msg.extend_from_slice(&x.to_le_bytes());
        u_msg.extend_from_slice(&acc.reduce().to_le_bytes());
        rows[m_bits..].zeroize();
        rows.truncate(m_bits);
        (meta, u_msg, rows)
    }

    fn clear_pending(&mut self) {
        self.pending_rows.zeroize();
        self.pending_rows.clear();
        self.pending_bits.zeroize();
        self.pending_bits.clear();
    }

    fn copee_recv(&mut self, meta: u64, n_elems: usize, tau_msg: &[u8]) -> io::Result<Vec<Ext5>> {
        let m_bits = n_elems * FP_BITS;
        if tau_msg.len() != m_bits * 40 || self.pending_rows.len() != m_bits {
            self.clear_pending();
            return Err(invalid("invalid COPEe tau message length"));
        }
        let mut out = vec![Ext5::ZERO; n_elems];
        for l in 0..n_elems {
            let mut acc = Ext5::ZERO;
            for r in 0..FP_BITS {
                let idx = l * FP_BITS + r;
                let tau = field::decode_ext5(&tau_msg[idx * 40..(idx + 1) * 40])?;
                let tb = Ext5::from_raw_u64s(cr_hash_fps::<5>(TAG_COPEE_EXT5, meta, idx as u64, self.pending_rows[idx]))
                    .expect("canonical cr_hash_fps");
                let u = if self.pending_bits[idx] == 0 { tb } else { tb + tau };
                acc += u;
            }
            out[l] = acc;
        }
        self.clear_pending();
        Ok(out)
    }

    fn mul2_recv(&mut self, meta: u64, n_elems: usize, tau_msg: &[u8]) -> io::Result<(Vec<u64>, Vec<u64>)> {
        let m_bits = n_elems * FP_BITS;
        if tau_msg.len() != m_bits * 16 || self.pending_rows.len() != m_bits {
            self.clear_pending();
            return Err(invalid("invalid mul2 tau message length"));
        }
        let words = field::decode_fps(tau_msg)?;
        let mut u1 = vec![0u64; n_elems];
        let mut u2 = vec![0u64; n_elems];
        for l in 0..n_elems {
            let (mut a1, mut a2) = (0u64, 0u64);
            for r in 0..FP_BITS {
                let idx = l * FP_BITS + r;
                let tb = cr_hash_fps::<2>(TAG_MUL2_FP61, meta, idx as u64, self.pending_rows[idx]);
                if self.pending_bits[idx] == 0 {
                    a1 = field::add(a1, tb[0]);
                    a2 = field::add(a2, tb[1]);
                } else {
                    a1 = field::add(a1, field::add(tb[0], words[2 * idx]));
                    a2 = field::add(a2, field::add(tb[1], words[2 * idx + 1]));
                }
            }
            u1[l] = a1;
            u2[l] = a2;
        }
        self.clear_pending();
        Ok((u1, u2))
    }

    fn dot2_recv(&mut self, meta: u64, n_elems: usize, tau_msg: &[u8]) -> io::Result<(u64, u64)> {
        let m_bits = n_elems * FP_BITS;
        if tau_msg.len() != m_bits * 16 || self.pending_rows.len() != m_bits {
            self.clear_pending();
            return Err(invalid("invalid dot2 tau message length"));
        }
        let words = field::decode_fps(tau_msg)?;
        let mut u1 = 0u64;
        let mut u2 = 0u64;
        for idx in 0..m_bits {
            let tb = cr_hash_fps::<2>(TAG_DOT2_FP61, meta, idx as u64, self.pending_rows[idx]);
            if self.pending_bits[idx] == 0 {
                u1 = field::add(u1, tb[0]);
                u2 = field::add(u2, tb[1]);
            } else {
                u1 = field::add(u1, field::add(tb[0], words[2 * idx]));
                u2 = field::add(u2, field::add(tb[1], words[2 * idx + 1]));
            }
        }
        self.clear_pending();
        Ok((u1, u2))
    }
}

/// Directed OT-extension endpoints for one peer `peer_id != id`.
struct PeerChannel {
    peer_id: usize,
    sender: IknpSender,
    receiver: IknpReceiver,
}

/// All `2 * (N - 1)` directed OT-extension endpoints held by one custodian across an `N`-custodian
/// committee (`2 <= N <= 64`). Contains zero shared seeds with any third party.
///
/// Every method that returns `Err` leaves the endpoints unusable for good: the caller must drop
/// (and thereby zeroize) the mesh and never extend from it again.
pub struct PeerOleMesh {
    channels: Vec<PeerChannel>,
}

impl Zeroize for PeerOleMesh {
    fn zeroize(&mut self) {
        for ch in &mut self.channels {
            ch.sender.zeroize();
            ch.receiver.zeroize();
        }
    }
}

impl PeerOleMesh {
    /// Local-only adversarial behaviour for tests (never reachable from a wire command): as
    /// receiver, flip row 0 of every column in `columns` of each extension message.
    pub fn inject_inconsistent_choice_columns(&mut self, columns: u128) {
        for ch in &mut self.channels {
            ch.receiver.fault_columns = columns;
        }
    }

    /// True once every secret of all `2 * (N - 1)` endpoints has been wiped.
    pub fn is_zeroized(&self) -> bool {
        let sender = |s: &IknpSender| s.delta == 0 && s.seeds.iter().all(|k| *k == [0u8; 32]);
        let receiver = |r: &IknpReceiver| {
            r.seeds.iter().all(|k| *k == [[0u8; 32]; 2]) && r.pending_rows.is_empty() && r.pending_bits.is_empty()
        };
        self.channels.iter().all(|ch| sender(&ch.sender) && receiver(&ch.receiver))
    }

    /// Run post-quantum RLWE 1-out-of-2 base OTs across all `N * (N - 1)` directed peer channels.
    pub fn setup(mesh: &mut Mesh, rng: &mut OsEntropy, realm: u64) -> io::Result<Self> {
        let id = mesh.id;
        let peer_ids = mesh.peer_ids();

        let own_seed = Zeroizing::new(rng.seed32());
        let mut domain = b"pm/ole-crs/v3".to_vec();
        domain.extend_from_slice(&realm.to_le_bytes());
        let parts = mesh.commit_reveal(rng, &domain, &*own_seed, false)?;
        let mut crs_seed = [0u8; 32];
        for bytes in parts {
            let s: [u8; 32] = bytes.try_into().map_err(|_| invalid("invalid CRS seed length"))?;
            for (a, b) in crs_seed.iter_mut().zip(s) {
                *a ^= b;
            }
        }

        // Round 1: `id` acts as Base OT Receiver (= IKNP Sender) towards every peer `j != id`.
        let mut pendings = Vec::with_capacity(peer_ids.len());
        let mut pk0_msgs = Vec::with_capacity(peer_ids.len());
        for &peer_id in &peer_ids {
            let (pend, pk0_msg) = base_ot_receiver_round1(rng, &crs_seed, id, peer_id);
            pendings.push(pend);
            pk0_msgs.push((peer_id, pk0_msg));
        }
        let pk0_refs: Vec<(usize, &[u8])> = pk0_msgs.iter().map(|(pid, m)| (*pid, m.as_slice())).collect();
        let pk0_from = mesh.exchange_directed_all(&pk0_refs)?;
        drop(pk0_msgs);

        // Round 2: `id` acts as Base OT Sender (= IKNP Receiver) for every peer `j != id`.
        let mut receivers = Vec::with_capacity(peer_ids.len());
        let mut ct_msgs = Vec::with_capacity(peer_ids.len());
        for (peer_id, pk0_msg) in &pk0_from {
            let (recv, ct_msg) = base_ot_sender_round2(rng, &crs_seed, *peer_id, id, pk0_msg)?;
            receivers.push(recv);
            ct_msgs.push((*peer_id, ct_msg));
        }
        let ct_refs: Vec<(usize, &[u8])> = ct_msgs.iter().map(|(pid, m)| (*pid, m.as_slice())).collect();
        let ct_from = mesh.exchange_directed_all(&ct_refs)?;
        drop(ct_msgs);

        let mut channels = Vec::with_capacity(peer_ids.len());
        for (((&peer_id, pend), receiver), (from_pid, ct_msg)) in
            peer_ids.iter().zip(pendings).zip(receivers).zip(ct_from)
        {
            debug_assert_eq!(peer_id, from_pid);
            let sender = base_ot_receiver_finish(pend, id, peer_id, &ct_msg)?;
            channels.push(PeerChannel { peer_id, sender, receiver });
        }

        Ok(Self { channels })
    }

    /// Authenticate `N`-of-`N` additive value shares `x_i` under `N`-of-`N` global MAC key `alpha = sum alpha_j`.
    /// Returns custodian `id`'s additive `B61Ext5` MAC shares `m_i` such that `sum m_j = alpha * sum x_j`.
    pub fn authenticate_batch(
        &mut self,
        mesh: &mut Mesh,
        rng: &mut OsEntropy,
        alpha_i: Ext5,
        x_i: &[u64],
    ) -> io::Result<Vec<Ext5>> {
        let n_peers = self.channels.len();
        if n_peers + 1 != mesh.n_parties() {
            return Err(invalid("OLE mesh size mismatch"));
        }
        let mut macs = Vec::with_capacity(x_i.len());
        for chunk in x_i.chunks(CHUNK_ELEMS) {
            let n = chunk.len();
            let mut metas = Vec::with_capacity(n_peers);
            let mut u_msgs = Vec::with_capacity(n_peers);
            for ch in &mut self.channels {
                let (meta, u_msg) = ch.receiver.prepare_choice(rng, chunk);
                metas.push(meta);
                u_msgs.push((ch.peer_id, u_msg));
            }
            let u_refs: Vec<(usize, &[u8])> = u_msgs.iter().map(|(pid, m)| (*pid, m.as_slice())).collect();
            let u_from = mesh.exchange_directed_all(&u_refs)?;
            drop(u_msgs);

            let mut s_all = Vec::with_capacity(n_peers);
            let mut tau_msgs = Vec::with_capacity(n_peers);
            for (ch, (pid, u_msg)) in self.channels.iter_mut().zip(&u_from) {
                debug_assert_eq!(ch.peer_id, *pid);
                let (s, tau_msg) = ch.sender.copee_send(alpha_i, n, u_msg)?;
                s_all.push(s);
                tau_msgs.push((ch.peer_id, tau_msg));
            }
            let tau_refs: Vec<(usize, &[u8])> = tau_msgs.iter().map(|(pid, m)| (*pid, m.as_slice())).collect();
            let tau_from = mesh.exchange_directed_all(&tau_refs)?;
            drop(tau_msgs);

            let mut r_all = Vec::with_capacity(n_peers);
            for ((ch, meta), (pid, tau_msg)) in self.channels.iter_mut().zip(metas).zip(&tau_from) {
                debug_assert_eq!(ch.peer_id, *pid);
                r_all.push(ch.receiver.copee_recv(meta, n, tau_msg)?);
            }

            for l in 0..n {
                let mut m = alpha_i.mul_base_u64(chunk[l]);
                for p in 0..n_peers {
                    m = m + s_all[p][l] + r_all[p][l];
                }
                macs.push(m);
            }
        }
        Ok(macs)
    }

    /// Compute `N`-of-`N` elementwise `F_p61` product shares `([x1 * y], [x2 * y])` in a single IKNP pass on `y`.
    pub fn elem2_shares(
        &mut self,
        mesh: &mut Mesh,
        rng: &mut OsEntropy,
        x1_i: &[u64],
        x2_i: &[u64],
        y_i: &[u64],
    ) -> io::Result<(Vec<u64>, Vec<u64>)> {
        assert_eq!(x1_i.len(), y_i.len());
        assert_eq!(x2_i.len(), y_i.len());
        let n_peers = self.channels.len();
        if n_peers + 1 != mesh.n_parties() {
            return Err(invalid("OLE mesh size mismatch"));
        }
        let mut z1 = Vec::with_capacity(y_i.len());
        let mut z2 = Vec::with_capacity(y_i.len());

        for ((c_x1, c_x2), c_y) in x1_i.chunks(CHUNK_ELEMS).zip(x2_i.chunks(CHUNK_ELEMS)).zip(y_i.chunks(CHUNK_ELEMS)) {
            let n = c_y.len();
            let mut metas = Vec::with_capacity(n_peers);
            let mut u_msgs = Vec::with_capacity(n_peers);
            for ch in &mut self.channels {
                let (meta, u_msg) = ch.receiver.prepare_choice(rng, c_y);
                metas.push(meta);
                u_msgs.push((ch.peer_id, u_msg));
            }
            let u_refs: Vec<(usize, &[u8])> = u_msgs.iter().map(|(pid, m)| (*pid, m.as_slice())).collect();
            let u_from = mesh.exchange_directed_all(&u_refs)?;
            drop(u_msgs);

            let mut s_all = Vec::with_capacity(n_peers);
            let mut tau_msgs = Vec::with_capacity(n_peers);
            for (ch, (pid, u_msg)) in self.channels.iter_mut().zip(&u_from) {
                debug_assert_eq!(ch.peer_id, *pid);
                let (s1, s2, tau_msg) = ch.sender.mul2_send(c_x1, c_x2, u_msg)?;
                s_all.push((s1, s2));
                tau_msgs.push((ch.peer_id, tau_msg));
            }
            let tau_refs: Vec<(usize, &[u8])> = tau_msgs.iter().map(|(pid, m)| (*pid, m.as_slice())).collect();
            let tau_from = mesh.exchange_directed_all(&tau_refs)?;
            drop(tau_msgs);

            let mut r_all = Vec::with_capacity(n_peers);
            for ((ch, meta), (pid, tau_msg)) in self.channels.iter_mut().zip(metas).zip(&tau_from) {
                debug_assert_eq!(ch.peer_id, *pid);
                r_all.push(ch.receiver.mul2_recv(meta, n, tau_msg)?);
            }

            for l in 0..n {
                let mut p1 = field::mul(c_x1[l], c_y[l]);
                let mut p2 = field::mul(c_x2[l], c_y[l]);
                for p in 0..n_peers {
                    p1 = field::add(p1, field::add(s_all[p].0[l], r_all[p].0[l]));
                    p2 = field::add(p2, field::add(s_all[p].1[l], r_all[p].1[l]));
                }
                z1.push(p1);
                z2.push(p2);
            }
        }
        Ok((z1, z2))
    }

    /// Compute `N`-of-`N` `F_p61` dot-product shares `([<x1, y_j>], [<x2, y_j>])` across `ys_i`.
    pub fn dot2_shares(
        &mut self,
        mesh: &mut Mesh,
        rng: &mut OsEntropy,
        x1_i: &[u64],
        x2_i: &[u64],
        ys_i: &[&[u64]],
    ) -> io::Result<(Vec<u64>, Vec<u64>)> {
        let d = x1_i.len();
        assert_eq!(x2_i.len(), d);
        let n_peers = self.channels.len();
        if n_peers + 1 != mesh.n_parties() {
            return Err(invalid("OLE mesh size mismatch"));
        }
        let mut out1 = vec![0u64; ys_i.len()];
        let mut out2 = vec![0u64; ys_i.len()];

        for (j, y_i) in ys_i.iter().enumerate() {
            assert_eq!(y_i.len(), d);
            let mut acc1 = crate::erasure_attestation::dot(x1_i, y_i);
            let mut acc2 = crate::erasure_attestation::dot(x2_i, y_i);

            for ((c_x1, c_x2), c_y) in
                x1_i.chunks(CHUNK_ELEMS).zip(x2_i.chunks(CHUNK_ELEMS)).zip(y_i.chunks(CHUNK_ELEMS))
            {
                let n = c_y.len();
                let mut metas = Vec::with_capacity(n_peers);
                let mut u_msgs = Vec::with_capacity(n_peers);
                for ch in &mut self.channels {
                    let (meta, u_msg) = ch.receiver.prepare_choice(rng, c_y);
                    metas.push(meta);
                    u_msgs.push((ch.peer_id, u_msg));
                }
                let u_refs: Vec<(usize, &[u8])> = u_msgs.iter().map(|(pid, m)| (*pid, m.as_slice())).collect();
                let u_from = mesh.exchange_directed_all(&u_refs)?;
                drop(u_msgs);

                let mut s_all = Vec::with_capacity(n_peers);
                let mut tau_msgs = Vec::with_capacity(n_peers);
                for (ch, (pid, u_msg)) in self.channels.iter_mut().zip(&u_from) {
                    debug_assert_eq!(ch.peer_id, *pid);
                    let (s1, s2, tau_msg) = ch.sender.dot2_send(c_x1, c_x2, u_msg)?;
                    s_all.push((s1, s2));
                    tau_msgs.push((ch.peer_id, tau_msg));
                }
                let tau_refs: Vec<(usize, &[u8])> = tau_msgs.iter().map(|(pid, m)| (*pid, m.as_slice())).collect();
                let tau_from = mesh.exchange_directed_all(&tau_refs)?;
                drop(tau_msgs);

                for ((ch, meta), (pid, tau_msg)) in self.channels.iter_mut().zip(metas).zip(&tau_from) {
                    debug_assert_eq!(ch.peer_id, *pid);
                    let (r1, r2) = ch.receiver.dot2_recv(meta, n, tau_msg)?;
                    acc1 = field::add(acc1, r1);
                    acc2 = field::add(acc2, r2);
                }
                for (s1, s2) in s_all {
                    acc1 = field::add(acc1, s1);
                    acc2 = field::add(acc2, s2);
                }
            }
            out1[j] = acc1;
            out2[j] = acc2;
        }
        Ok((out1, out2))
    }
}

/// Encode an `(F_p61, Ext5)` vector into bytes for zero-sum peer exchange.
pub(crate) fn encode_avec_bytes(v: &[u64], m: &[Ext5]) -> Zeroizing<Vec<u8>> {
    debug_assert_eq!(v.len(), m.len());
    let mut w = W::default().u64(v.len() as u64);
    for (&vi, mi) in v.iter().zip(m) {
        w.0.extend_from_slice(&vi.to_le_bytes());
        w.0.extend_from_slice(&mi.to_bytes());
    }
    Zeroizing::new(w.0)
}

/// Decode canonical `(F_p61, Ext5)` shares from peer bytes into a zeroize-on-drop [`AVec`].
pub(crate) fn decode_avec_bytes(bytes: &[u8], expected_len: usize) -> io::Result<AVec> {
    if bytes.len() != 8 + expected_len * 48 {
        return Err(invalid("invalid zero-sum share length"));
    }
    let mut r = R::new(bytes);
    let len = usize::try_from(r.u64()?).map_err(|_| invalid("invalid length"))?;
    if len != expected_len {
        return Err(invalid("mismatched zero-sum share count"));
    }
    let mut out = AVec { v: Vec::with_capacity(len), m: Vec::with_capacity(len) };
    for i in 0..len {
        let off = 8 + i * 48;
        out.v.push(field::decode_fp(&bytes[off..off + 8])?);
        out.m.push(field::decode_ext5(&bytes[off + 8..off + 48])?);
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;
    use std::os::unix::net::UnixStream;
    use crate::wire::Link;

    #[test]
    fn negacyclic_ntt_matches_schoolbook_polynomial_product() {
        let mut rng = OsEntropy::open().unwrap();
        let mut a = [0u64; RLWE_N];
        let mut b = [0u64; RLWE_N];
        for i in 0..RLWE_N {
            a[i] = sample_fp_os(&mut rng);
            b[i] = sample_fp_os(&mut rng);
        }

        let mut expected = [0u64; RLWE_N];
        for i in 0..RLWE_N {
            for j in 0..RLWE_N {
                let prod = field::mul(a[i], b[j]);
                if i + j < RLWE_N {
                    expected[i + j] = field::add(expected[i + j], prod);
                } else {
                    expected[i + j - RLWE_N] = field::sub(expected[i + j - RLWE_N], prod);
                }
            }
        }

        let mut fa = a;
        let mut fb = b;
        ntt(&mut fa);
        let mut roundtrip = fa;
        intt(&mut roundtrip);
        assert_eq!(roundtrip, a);

        ntt(&mut fb);
        let mut fc = [0u64; RLWE_N];
        for i in 0..RLWE_N {
            fc[i] = field::mul(fa[i], fb[i]);
        }
        intt(&mut fc);
        assert_eq!(fc, expected);
    }

    #[test]
    fn bit_matrix_transpose_matches_reference() {
        let mut rng = OsEntropy::open().unwrap();
        let cols: [Zeroizing<Vec<u64>>; BASE_OTS] = std::array::from_fn(|_| {
            let mut b = [0u8; 24];
            rng.fill(&mut b);
            Zeroizing::new(vec![
                u64::from_le_bytes(b[0..8].try_into().unwrap()),
                u64::from_le_bytes(b[8..16].try_into().unwrap()),
                u64::from_le_bytes(b[16..24].try_into().unwrap()),
            ])
        });
        let m_bits = 155;
        let rows = transpose_columns_to_rows(&cols, m_bits);
        for r in 0..m_bits {
            let blk = r / 64;
            let bit_in_blk = r % 64;
            for c in 0..BASE_OTS {
                let want = ((cols[c][blk] >> bit_in_blk) & 1) as u128;
                let got = (rows[r] >> c) & 1;
                assert_eq!(got, want, "mismatch at row {r}, col {c}");
            }
        }
    }

    #[test]
    fn rlwe_base_ot_recovers_exact_chosen_seeds_and_rejects_unreduced() {
        let mut rng = OsEntropy::open().unwrap();
        let crs = rng.seed32();
        let (pend, pk0_msg) = base_ot_receiver_round1(&mut rng, &crs, 0, 1);
        let delta_copy = *pend.delta_bits;
        let (iknp_recv, mut ct_msg) = base_ot_sender_round2(&mut rng, &crs, 0, 1, &pk0_msg).unwrap();

        let mut bad_ct = ct_msg.clone();
        bad_ct[0..8].copy_from_slice(&P61.to_le_bytes());
        let (pend_bad, pk0_bad) = base_ot_receiver_round1(&mut rng, &crs, 0, 1);
        let (_, mut ct_bad2) = base_ot_sender_round2(&mut rng, &crs, 0, 1, &pk0_bad).unwrap();
        ct_bad2[8..16].copy_from_slice(&u64::MAX.to_le_bytes());
        assert!(base_ot_receiver_finish(pend_bad, 0, 1, &ct_bad2).is_err());

        let iknp_send = base_ot_receiver_finish(pend, 0, 1, &ct_msg).unwrap();
        ct_msg.zeroize();
        for k in 0..BASE_OTS {
            let b = delta_copy[k] as usize;
            assert_eq!(iknp_send.seeds[k], iknp_recv.seeds[k][b]);
            assert_ne!(iknp_send.seeds[k], iknp_recv.seeds[k][1 - b]);
        }
    }

    /// Bit-serial reference multiplication in `GF(2)[X] / (X^128 + X^7 + X^2 + X + 1)`.
    fn gf128_mul_reference(a: u128, b: u128) -> u128 {
        let (mut acc, mut cur) = (0u128, a);
        for i in 0..128 {
            if (b >> i) & 1 == 1 {
                acc ^= cur;
            }
            let carry = cur >> 127;
            cur = (cur << 1) ^ (carry * 0x87);
        }
        acc
    }

    fn random_u128(rng: &mut OsEntropy) -> u128 {
        let mut b = [0u8; 16];
        rng.fill(&mut b);
        u128::from_le_bytes(b)
    }

    #[test]
    fn gf128_accumulator_matches_bit_serial_reference() {
        assert_eq!(gf128_mul(1 << 127, 2), 0x87);
        assert_eq!(gf128_mul(1, 1), 1);
        let mut rng = OsEntropy::open().unwrap();
        for _ in 0..2000 {
            let (a, b, c) = (random_u128(&mut rng), random_u128(&mut rng), random_u128(&mut rng));
            assert_eq!(gf128_mul(a, b), gf128_mul_reference(a, b));
            assert_eq!(gf128_mul(a, b), gf128_mul(b, a));
            assert_eq!(gf128_mul(gf128_mul(a, b), c), gf128_mul(a, gf128_mul(b, c)));
            let mut acc = Gf128Acc::default();
            acc.add_product(a, c);
            acc.add_product(b, c);
            assert_eq!(acc.reduce(), gf128_mul(a ^ b, c));
        }
    }

    /// Directed endpoint pair with base-OT seeds laid out as `PeerOleMesh::setup` leaves them.
    fn endpoint_pair(rng: &mut OsEntropy, delta: u128) -> (IknpSender, IknpReceiver) {
        let mut pairs = Zeroizing::new([[[0u8; 32]; 2]; BASE_OTS]);
        let mut chosen = Zeroizing::new([[0u8; 32]; BASE_OTS]);
        for k in 0..BASE_OTS {
            pairs[k] = [rng.seed32(), rng.seed32()];
            chosen[k] = pairs[k][((delta >> k) & 1) as usize];
        }
        (
            IknpSender { delta, seeds: chosen, seq: 0, iknp_sender_id: 0, iknp_receiver_id: 1 },
            IknpReceiver {
                seeds: pairs,
                seq: 0,
                iknp_sender_id: 0,
                iknp_receiver_id: 1,
                pending_rows: Vec::new(),
                pending_bits: Vec::new(),
                fault_columns: 0,
            },
        )
    }

    /// One COPEe extension; `Ok(true)` iff the two outputs are additive shares of `alpha * x`.
    fn copee_round(
        rng: &mut OsEntropy,
        sender: &mut IknpSender,
        receiver: &mut IknpReceiver,
        vals: &[u64],
        tamper: impl FnOnce(&mut Vec<u8>),
    ) -> io::Result<bool> {
        let alpha = sample_ext5_os(rng);
        let (meta, mut u_msg) = receiver.prepare_choice(rng, vals);
        tamper(&mut u_msg);
        let (s, tau) = sender.copee_send(alpha, vals.len(), &u_msg)?;
        let r = receiver.copee_recv(meta, vals.len(), &tau)?;
        Ok((0..vals.len()).all(|l| s[l] + r[l] == alpha.mul_base_u64(vals[l])))
    }

    #[test]
    fn kos_extension_is_correct_and_rejects_malformed_frames() {
        let mut rng = OsEntropy::open().unwrap();
        let delta = random_u128(&mut rng);
        let (mut snd, mut rcv) = endpoint_pair(&mut rng, delta);
        let vals = sample_fps_os(&mut rng, 3);
        // Several extensions in a row exercise the seed ratchet under the longer row count.
        for _ in 0..3 {
            assert!(copee_round(&mut rng, &mut snd, &mut rcv, &vals, |_| {}).unwrap());
        }
        let len = kos_u_msg_len(vals.len());
        assert_eq!(len, 8 + BASE_OTS * 6 * 8 + 32);
        let malformed: [Box<dyn FnOnce(&mut Vec<u8>)>; 5] = [
            Box::new(|u| u[0] ^= 1),
            Box::new(|u| u.truncate(u.len() - 1)),
            Box::new(|u| u.push(0)),
            Box::new(move |u| u[len - 32] ^= 1),
            Box::new(move |u| u[len - 1] ^= 0x80),
        ];
        for (case, tamper) in malformed.into_iter().enumerate() {
            let (mut snd, mut rcv) = endpoint_pair(&mut rng, delta);
            let err = copee_round(&mut rng, &mut snd, &mut rcv, &vals, tamper).unwrap_err();
            // A wrong tag or length is a framing error; a wrong `x` or `t` fails the check itself.
            assert_eq!(kos_check_failure(&err).is_some(), case >= 3, "case {case}");
        }
    }

    #[test]
    fn rejects_single_column_probe_exactly_when_it_guesses_delta_wrong() {
        let mut rng = OsEntropy::open().unwrap();
        let delta = random_u128(&mut rng);
        let vals = sample_fps_os(&mut rng, 2);
        let m_ext = vals.len() * FP_BITS + KOS_CHECK_ROWS;
        let n_blocks = m_ext.div_ceil(64);
        let (mut aborted_zero_guess, mut aborted_one_guess) = (0u32, 0u32);
        for k in 0..BASE_OTS {
            let delta_k = (delta >> k) & 1 == 1;

            // Guess `delta_k = 0`: flip row 0 of column `k` and answer the check honestly.
            let (mut snd, mut rcv) = endpoint_pair(&mut rng, delta);
            rcv.fault_columns = 1u128 << k;
            match copee_round(&mut rng, &mut snd, &mut rcv, &vals, |_| {}) {
                // A right guess is invisible to the sender: its rows are the honest ones.
                Ok(correct) => assert!(correct && !delta_k, "column {k}"),
                Err(e) => {
                    assert!(kos_check_failure(&e).is_some() && delta_k, "column {k}: {e}");
                    aborted_zero_guess += 1;
                }
            }

            // Guess `delta_k = 1`: same flip, and fold `chi_0 * X^k` into `t`.
            let (mut snd, mut rcv) = endpoint_pair(&mut rng, delta);
            rcv.fault_columns = 1u128 << k;
            let outcome = copee_round(&mut rng, &mut snd, &mut rcv, &vals, |u| {
                let cols = &u[8..8 + BASE_OTS * n_blocks * 8];
                let chi_0 = next_chi(&mut kos_chi_stream(0, 1, 0, m_ext, cols));
                let at = u.len() - 16;
                let t = u128::from_le_bytes(u[at..].try_into().unwrap()) ^ gf128_mul(1u128 << k, chi_0);
                u[at..].copy_from_slice(&t.to_le_bytes());
            });
            match outcome {
                Ok(_) => assert!(delta_k, "column {k}"),
                Err(e) => {
                    assert!(kos_check_failure(&e).is_some() && !delta_k, "column {k}: {e}");
                    aborted_one_guess += 1;
                }
            }
        }
        // Whatever it guesses, a probe of column `k` aborts for exactly one value of `delta_k`.
        assert_eq!(aborted_zero_guess, delta.count_ones());
        assert_eq!(aborted_one_guess, delta.count_zeros());
    }

    #[test]
    fn rejects_wide_inconsistent_choice_unless_delta_vanishes_on_it() {
        let mut rng = OsEntropy::open().unwrap();
        let vals = sample_fps_os(&mut rng, 2);
        // An honestly answered deviation in the column set `S` passes exactly when `delta` is zero
        // on all of `S`. For the 28 random deltas that has probability 2^-64 per case; the fixed
        // sparse deltas show the one event in which it does pass.
        let mut deltas = vec![u128::MAX, 1u128 << 127, 1, 0x5555_5555_5555_5555_5555_5555_5555_5555];
        deltas.extend((0..28).map(|_| random_u128(&mut rng)));
        let mut passed = 0;
        for (i, delta) in deltas.into_iter().enumerate() {
            for columns in [u128::MAX >> 64, u128::MAX << 64, u128::MAX >> 1] {
                let (mut snd, mut rcv) = endpoint_pair(&mut rng, delta);
                rcv.fault_columns = columns;
                match copee_round(&mut rng, &mut snd, &mut rcv, &vals, |_| {}) {
                    Ok(correct) => {
                        assert!(correct && delta & columns == 0 && i < 4);
                        passed += 1;
                    }
                    Err(e) => assert!(kos_check_failure(&e).is_some() && delta & columns != 0),
                }
            }
        }
        assert_eq!(passed, 3);

        // Flipping row 0 in ALL columns and accounting for it in `x` is not a deviation: it is
        // the honest message for the input with bit 0 flipped, and the sender must accept it.
        let delta = random_u128(&mut rng);
        let (mut snd, mut rcv) = endpoint_pair(&mut rng, delta);
        let alpha = sample_ext5_os(&mut rng);
        rcv.fault_columns = u128::MAX;
        let (meta, mut u_msg) = rcv.prepare_choice(&mut rng, &vals);
        let m_ext = vals.len() * FP_BITS + KOS_CHECK_ROWS;
        let at = u_msg.len() - 32;
        let chi_0 = next_chi(&mut kos_chi_stream(0, 1, 0, m_ext, &u_msg[8..at]));
        let x = u128::from_le_bytes(u_msg[at..at + 16].try_into().unwrap()) ^ chi_0;
        u_msg[at..at + 16].copy_from_slice(&x.to_le_bytes());
        let (s, tau) = snd.copee_send(alpha, vals.len(), &u_msg).unwrap();
        rcv.pending_bits[0] ^= 1;
        let r = rcv.copee_recv(meta, vals.len(), &tau).unwrap();
        assert_eq!(s[0] + r[0], alpha.mul_base_u64(vals[0] ^ 1));
        assert_eq!(s[1] + r[1], alpha.mul_base_u64(vals[1]));
    }

    #[test]
    fn kos_check_rows_hide_the_choice_bits_in_x() {
        // With the same inputs and the same PRG columns, `x` still changes from run to run:
        // it is masked by the fresh choice bits of the check rows.
        let mut rng = OsEntropy::open().unwrap();
        let vals = sample_fps_os(&mut rng, 2);
        let mut seen = std::collections::BTreeSet::new();
        for _ in 0..16 {
            let (_, mut rcv) = endpoint_pair(&mut rng, 0);
            let (_, u_msg) = rcv.prepare_choice(&mut rng, &vals);
            let at = u_msg.len() - 32;
            seen.insert(u_msg[at..at + 16].to_vec());
        }
        assert_eq!(seen.len(), 16);
    }

    #[test]
    fn endpoints_zeroize_every_secret() {
        let mut rng = OsEntropy::open().unwrap();
        let vals = sample_fps_os(&mut rng, 2);
        let mut ends: Vec<(IknpSender, IknpReceiver)> =
            (0..2)
                .map(|_| {
                    let delta = random_u128(&mut rng) | 1;
                    endpoint_pair(&mut rng, delta)
                })
                .collect();
        for (_, rcv) in ends.iter_mut() {
            let _ = rcv.prepare_choice(&mut rng, &vals);
        }
        let (s1, r1) = ends.pop().unwrap();
        let (s0, r0) = ends.pop().unwrap();
        let mut mesh = PeerOleMesh {
            channels: vec![
                PeerChannel { peer_id: 1, sender: s0, receiver: r0 },
                PeerChannel { peer_id: 2, sender: s1, receiver: r1 },
            ],
        };
        assert!(!mesh.is_zeroized());
        mesh.zeroize();
        assert!(mesh.is_zeroized());
        assert_eq!((mesh.channels[0].sender.seq, mesh.channels[1].receiver.seq), (0, 0));
    }

    fn connected_meshes(n_parties: usize) -> Vec<Mesh> {
        let mut peers: Vec<BTreeMap<usize, (Link, Link)>> = (0..n_parties).map(|_| BTreeMap::new()).collect();
        for i in 0..n_parties {
            for j in (i + 1)..n_parties {
                let (i_to_j_tx, i_to_j_rx) = UnixStream::pair().unwrap();
                let (j_to_i_tx, j_to_i_rx) = UnixStream::pair().unwrap();
                peers[i].insert(j, (Link::new(j_to_i_rx), Link::new(i_to_j_tx)));
                peers[j].insert(i, (Link::new(i_to_j_rx), Link::new(j_to_i_tx)));
            }
        }
        peers.into_iter().enumerate().map(|(id, p)| Mesh::from_peers(id, p)).collect()
    }

    fn assert_n_party_ole_mesh(n_parties: usize, len: usize) {
        let meshes = connected_meshes(n_parties);
        let out: Vec<_> = std::thread::scope(|sc| {
            meshes
                .into_iter()
                .map(|mut mesh| {
                    sc.spawn(move || {
                        let mut rng = OsEntropy::open().unwrap();
                        let alpha_i = sample_ext5_os(&mut rng);
                        let mut ole = PeerOleMesh::setup(&mut mesh, &mut rng, 99 + n_parties as u64).unwrap();
                        let x_i = sample_fps_os(&mut rng, len);
                        let x2_i = sample_fps_os(&mut rng, len);
                        let y_i = sample_fps_os(&mut rng, len);
                        let mac_i = ole.authenticate_batch(&mut mesh, &mut rng, alpha_i, &x_i).unwrap();
                        let (z1_i, z2_i) = ole.elem2_shares(&mut mesh, &mut rng, &x_i, &x2_i, &y_i).unwrap();
                        let (d1_i, d2_i) = ole.dot2_shares(&mut mesh, &mut rng, &x_i, &x2_i, &[&y_i]).unwrap();
                        (alpha_i, x_i, x2_i, y_i, mac_i, z1_i, z2_i, d1_i[0], d2_i[0])
                    })
                })
                .collect::<Vec<_>>()
                .into_iter()
                .map(|h| h.join().unwrap())
                .collect()
        });

        let alpha = out.iter().fold(Ext5::ZERO, |acc, r| acc + r.0);
        let mut want_dot1 = 0u64;
        let mut want_dot2 = 0u64;
        for k in 0..len {
            let x = out.iter().fold(0u64, |acc, r| field::add(acc, r.1[k]));
            let x2 = out.iter().fold(0u64, |acc, r| field::add(acc, r.2[k]));
            let y = out.iter().fold(0u64, |acc, r| field::add(acc, r.3[k]));
            let mac = out.iter().fold(Ext5::ZERO, |acc, r| acc + r.4[k]);
            assert_eq!(mac, alpha.mul_base_u64(x));
            let z1 = out.iter().fold(0u64, |acc, r| field::add(acc, r.5[k]));
            let z2 = out.iter().fold(0u64, |acc, r| field::add(acc, r.6[k]));
            assert_eq!(z1, field::mul(x, y));
            assert_eq!(z2, field::mul(x2, y));
            want_dot1 = field::add(want_dot1, field::mul(x, y));
            want_dot2 = field::add(want_dot2, field::mul(x2, y));
        }
        let got_dot1 = out.iter().fold(0u64, |acc, r| field::add(acc, r.7));
        let got_dot2 = out.iter().fold(0u64, |acc, r| field::add(acc, r.8));
        assert_eq!(got_dot1, want_dot1);
        assert_eq!(got_dot2, want_dot2);
    }

    #[test]
    fn three_party_ole_mesh_authenticates_and_multiplies_multi_chunk() {
        assert_n_party_ole_mesh(3, CHUNK_ELEMS + 73);
    }

    #[test]
    fn two_and_five_party_ole_mesh_authenticates_and_multiplies() {
        assert_n_party_ole_mesh(2, 137);
        assert_n_party_ole_mesh(5, 137);
    }
}
