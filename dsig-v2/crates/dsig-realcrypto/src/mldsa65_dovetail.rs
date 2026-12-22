// SPDX-License-Identifier: AGPL-3.0-or-later
//! A batch of `B = 2^b` FIPS 204 ML-DSA-65 verifications in one `OuterLab71` bit commitment and one
//! opening, after Dovetail (Centelles, Dao, Thaler, 2026): the hashing is proved over the binary
//! tower by the batched Keccak GKR and lifted to the prime field
//! ([`dsig_lattice_pcs::keccak_dovetail`]), and the module arithmetic and `UseHint` are integer
//! linear identities on the same bits.
//!
//! # Statement
//!
//! Per record `t`: the public key `pk_t`, the formatted message `M'_t` and the challenge hash
//! `c̃_t` (48 bytes, carried with the aggregate as in Zhang–Zhang's aggregate; the verifier
//! computes `c_t = SampleInBall(c̃_t)` from the first two `SHAKE256` blocks itself). The aggregate
//! proves that for every `t` there are `z_t, h_t` with
//! `verifyDecoded 2 (ExpandA ρ_t) t1_t μ_t c̃_t z_t h_t` (Lean `Dsig.Emit.MlDsa.verifyDecoded`;
//! `Dsig.Emit.MlDsaByteBridge` turns that into a byte signature `verify` accepts).
//!
//! # The committed record (`2^17` cells)
//!
//! * hash: the outputs of the seven permutations of `c̃ = SHAKE256(μ ‖ w1Encode(w1), 48)` (the
//!   first 384 bits of the last are the public `c̃` and are not stored), and the 6,144 bits of
//!   `w1Encode(w1)`; the permutation inputs are the chaining states XOR the padded blocks (the
//!   public `μ` and padding move to the right-hand side). No round state is committed.
//! * `z`: 1,280 top-weight words `z' = z + σ ∈ [0, 2σ]`, `σ = γ1 - β - 1` (`‖z‖_∞ < γ1 - β`).
//! * per coefficient of `w'_approx` (1,536): `w' ∈ [0, q - 1]` (23 bits), `L ∈ [0, γ2 - 1]` (18
//!   bits) and bits `δ+ δ- δ0 ω+ ω- s a b` with `h = δ+ + δ-` and (Lean
//!   `Dsig.Emit.MlDsa.Dovetail.hintCell_sound`)
//!   `w' = 2γ2 (w1 - δ+ + δ- + 16 ω+ - 16 ω-) + γ2 s + L + 1 - γ2`, `δ+ + δ- + δ0 = 1`,
//!   `s = δ+ + a`, `s + δ- + b = 1`, which force `w1 = UseHint(h, w')` exactly;
//! * the hint slack `55 - Σ h ∈ [0, 55]` (6 bits).
//!
//! # The module equation
//!
//! For six independent `β ∈ F_q^{6 × 256}` drawn after the commitment, the NTT-domain identity
//! `Σ_{r,j} β_{r,j} (ŵ'_r[j] - Σ_s Â_rs[j] ẑ_s[j] + ĉ[j] t̂_r[j]) ≡ 0 (mod q)` is a linear form in
//! the integer values `w'` and `z` (weights `NTT^T β_r` and `-NTT^T(Σ_r β_r ∘ Â_rs)`). Its integer
//! value `S` (`|S| < 2^57`) is `q Q` for a quotient `Q` the proof carries (`|Q| < 2^35`), so the
//! identity `Σ W w' + Σ W z' = q Q - K + σ Σ W_z` holds over `ℤ` iff it holds modulo `p`.
//!
//! # One opening
//!
//! The binary claim `H~(r_H) = v_h` becomes `C'(ξ)` through the lift; every identity above gets a
//! power of one challenge `α`; one `OuterLab71` opening with the `FastBool` bit test proves the
//! batched form, and the bit test is what bounds every word.

use std::sync::OnceLock;

use dsig_binfield::BinTranscript;
use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::keccak::{State, keccak_f, shake256, shake256_parts};
use dsig_field::par;
use dsig_field::poly::eq_table;
use dsig_field::transcript::WordChannel;
use dsig_lattice_pcs::commit::{OuterLab71Commitment, commit_bits_packed};
use dsig_lattice_pcs::dovetail_lift::{
    DovetailVerifyError, HashLift, LIFT_CHUNKS, check_lift, lift_eval, lift_poly_chunks, lift_wire_bytes,
};
use dsig_lattice_pcs::jl::ProveError;
use dsig_lattice_pcs::keccak_dovetail::{
    GkrProof, HashBatch, KeccakDovetailError, PermSlots, RecordLayout, ReductionProof, TowerHash, prove_hash,
    verify_hash,
};
use dsig_lattice_pcs::params::{ColumnKind, OuterLab71Params};
use dsig_lattice_pcs::prover::{LinearForm, OuterLab71Proof, prove_open_linear};
use dsig_lattice_pcs::verifier::{OuterLab71VerifyError, verify_open_linear};

use crate::mldsa65::{
    self, BETA, CTILDE_BYTES, GAMMA1, GAMMA2, K, L, N, OMEGA, PublicKey, Q, Signature, W1_BYTES, use_hint,
};

type Poly = [i64; N];

/// Cells of one record: `2^17`.
pub const RECORD_VARS: usize = 17;
/// Permutations of `c̃ = SHAKE256(μ ‖ w1Encode(w1), 48)`: `⌈(64 + 768 + 1) / 136⌉`.
pub const CHAIN: usize = 7;
const RATE_BITS: usize = 1088;
const MU_BITS: usize = 512;
const CT_BITS: usize = 8 * CTILDE_BYTES;
const W1_BITS: usize = 8 * W1_BYTES;
const STATE_BITS: usize = 1600;
const OUT_LAST: usize = 1600 * (CHAIN - 1);
const W1_AT: usize = OUT_LAST + STATE_BITS - CT_BITS;
const Z_AT: usize = W1_AT + W1_BITS;
const Z_BITS: usize = 20;
const HINT_AT: usize = Z_AT + Z_BITS * L * N;
/// Cells of one `UseHint` cell: `w'` (23), `L` (18) and eight bits.
const CELL: usize = 49;
const WP_OFF: usize = 0;
const LO_OFF: usize = 23;
const DP: usize = 41;
const DM: usize = 42;
const D0: usize = 43;
const OP: usize = 44;
const OM: usize = 45;
const S_BIT: usize = 46;
const A_BIT: usize = 47;
const B_BIT: usize = 48;
const SLACK_AT: usize = HINT_AT + CELL * K * N;
const SLACK_BITS: usize = 6;
const _: () = assert!(SLACK_AT + SLACK_BITS <= 1 << RECORD_VARS);

/// `σ = γ1 - β - 1`: `z' = z + σ ∈ [0, 2σ]`.
pub const SIGMA: i64 = GAMMA1 - BETA - 1;
const Z_MAX: u64 = 2 * SIGMA as u64;
const WP_MAX: u64 = Q as u64 - 1;
const L_MAX: u64 = GAMMA2 as u64 - 1;
const SLACK_MAX: u64 = OMEGA as u64;
/// Independent `F_q` combinations of the module equation (`q^-6 < 2^-137`).
pub const REPS: usize = 6;
/// `|Q| < 2^35` for every quotient.
pub const QUOTIENT_BOUND: i64 = 1 << 35;
/// Identities per record: four per `UseHint` cell, the hint weight, the module equation.
const IDENTITIES: usize = 4 * K * N + 1 + REPS;
const M_HINT: usize = 4 * K * N;

const _: () = assert!(Z_BITS == (64 - Z_MAX.leading_zeros()) as usize);
const _: () = assert!(23 == (64 - WP_MAX.leading_zeros()) && 18 == (64 - L_MAX.leading_zeros()));
const _: () = assert!(SLACK_BITS == (64 - SLACK_MAX.leading_zeros()) as usize);

// ---------------------------------------------------------------------------------------------
// Top-weight words (Lemma 3.1, Lean `Dsig.Crypto.DovetailBitLift.topWeight_image`)

fn tw_weights(m: u64) -> Vec<u64> {
    let n = (64 - m.leading_zeros()) as usize;
    let mut w: Vec<u64> = (0..n - 1).map(|k| 1u64 << k).collect();
    w.push(m + 1 - (1u64 << (n - 1)));
    w
}

fn tw_encode(m: u64, a: u64) -> u64 {
    assert!(a <= m);
    let n = 64 - m.leading_zeros();
    let half = 1u64 << (n - 1);
    if a < half { a } else { (a - (m + 1 - half)) | half }
}

struct Weights {
    z: Vec<u64>,
    wp: Vec<u64>,
    lo: Vec<u64>,
    slack: Vec<u64>,
}

fn weights() -> &'static Weights {
    static W: OnceLock<Weights> = OnceLock::new();
    W.get_or_init(|| Weights {
        z: tw_weights(Z_MAX),
        wp: tw_weights(WP_MAX),
        lo: tw_weights(L_MAX),
        slack: tw_weights(SLACK_MAX),
    })
}

// ---------------------------------------------------------------------------------------------
// The hash layout

/// The seven permutations of one record ([`CHAIN`]).
pub fn record_layout() -> &'static RecordLayout {
    static R: OnceLock<RecordLayout> = OnceLock::new();
    R.get_or_init(|| {
        let perms = (0..CHAIN)
            .map(|k| {
                let in_cells = (0..STATE_BITS)
                    .map(|j| {
                        let mut v = Vec::new();
                        if k > 0 {
                            v.push((1600 * (k - 1) + j) as u32);
                        }
                        if j < RATE_BITS {
                            let m = RATE_BITS * k + j;
                            if (MU_BITS..MU_BITS + W1_BITS).contains(&m) {
                                v.push((W1_AT + m - MU_BITS) as u32);
                            }
                        }
                        v
                    })
                    .collect();
                if k + 1 < CHAIN {
                    PermSlots::stored((1600 * k) as u32, in_cells)
                } else {
                    let out_cells =
                        (0..STATE_BITS).map(|j| (j >= CT_BITS).then(|| (OUT_LAST + j - CT_BITS) as u32)).collect();
                    PermSlots { out_cells, in_cells }
                }
            })
            .collect();
        RecordLayout { record_vars: RECORD_VARS, perms }
    })
}

/// `μ ‖ w1Encode(w1)` padded with `0x1F … 0x80` to seven rate blocks.
fn padded_message(mu: &[u8; 64], w1enc: &[u8]) -> Vec<u8> {
    let mut m = Vec::with_capacity(CHAIN * 136);
    m.extend_from_slice(mu);
    m.extend_from_slice(w1enc);
    let n = m.len();
    m.resize(CHAIN * 136, 0);
    m[n] ^= 0x1F;
    m[CHAIN * 136 - 1] ^= 0x80;
    m
}

fn block_state(bytes: &[u8]) -> State {
    let mut s = [0u64; 25];
    for (i, &b) in bytes.iter().enumerate() {
        s[i / 8] ^= (b as u64) << (8 * (i % 8));
    }
    s
}

// ---------------------------------------------------------------------------------------------
// Statement

/// One record's public data, computed by both sides from `(pk, M', c̃)`.
#[derive(Clone, Debug)]
pub struct PublicRecord {
    pub pk: PublicKey,
    pub tr: [u8; 64],
    pub mu: [u8; 64],
    pub c_tilde: [u8; CTILDE_BYTES],
    /// `SampleInBall(c̃)` on two blocks.
    pub c: [i32; N],
    a_hat: Vec<[Poly; L]>,
    /// `NTT(t1_r 2^13 mod q)`.
    t_hat: Vec<Poly>,
    /// `NTT(c mod q)`.
    c_hat: Poly,
}

impl PublicRecord {
    /// `None` for a malformed key or a `c̃` whose `SampleInBall` needs a third block (Lean
    /// `sampleInBall 2` is `none`, and `verifyDecoded 2` refuses).
    pub fn new(pk: &[u8], m_prime: &[u8], c_tilde: [u8; CTILDE_BYTES]) -> Option<Self> {
        let pk = PublicKey::from_bytes(pk)?;
        let c = mldsa65::sample_in_ball_blocks(&c_tilde, 2)?;
        let mut tr = [0u8; 64];
        shake256(&pk.bytes, &mut tr);
        let mut mu = [0u8; 64];
        shake256_parts(&[&tr, m_prime], &mut mu);
        let a_hat = mldsa65::expand_a_hat(&pk.rho);
        let t_hat = pk
            .t1
            .iter()
            .map(|t| {
                let mut p: Poly = core::array::from_fn(|i| ((t[i] as i64) << mldsa65::D) % Q);
                mldsa65::ntt(&mut p);
                p
            })
            .collect();
        let mut c_hat: Poly = core::array::from_fn(|i| (c[i] as i64).rem_euclid(Q));
        mldsa65::ntt(&mut c_hat);
        Some(Self { pk, tr, mu, c_tilde, c, a_hat, t_hat, c_hat })
    }

    fn public_input(&self, k: usize) -> State {
        if k == 0 || k + 1 == CHAIN {
            let m = padded_message(&self.mu, &[0u8; W1_BYTES]);
            block_state(&m[136 * k..136 * (k + 1)])
        } else {
            [0u64; 25]
        }
    }

    fn public_output(&self, k: usize) -> State {
        if k + 1 == CHAIN { block_state(&self.c_tilde) } else { [0u64; 25] }
    }
}

/// The records of a batch (a power of two of them) and the bytes the transcript binds.
pub struct Statement {
    pub records: Vec<PublicRecord>,
    publics: Vec<State>,
    public_outs: Vec<State>,
    digest: [u8; 32],
}

impl Statement {
    pub fn new(records: Vec<PublicRecord>) -> Self {
        assert!(records.len().is_power_of_two(), "a power of two of records");
        let mut publics = Vec::with_capacity(records.len() * CHAIN);
        let mut public_outs = Vec::with_capacity(records.len() * CHAIN);
        let mut parts: Vec<&[u8]> = vec![b"dsig-realcrypto/mldsa65-dovetail/v1"];
        for r in &records {
            for k in 0..CHAIN {
                publics.push(r.public_input(k));
                public_outs.push(r.public_output(k));
            }
            parts.extend_from_slice(&[&r.tr[..], &r.mu[..], &r.c_tilde[..]]);
        }
        let mut digest = [0u8; 32];
        shake256_parts(&parts, &mut digest);
        Self { records, publics, public_outs, digest }
    }

    pub fn len(&self) -> usize {
        self.records.len()
    }

    pub fn is_empty(&self) -> bool {
        self.records.is_empty()
    }

    /// `17 + b`: the variables of the committed table.
    pub fn num_vars(&self) -> usize {
        RECORD_VARS + self.records.len().trailing_zeros() as usize
    }

    fn hash_batch(&self) -> HashBatch<'_> {
        HashBatch {
            rec: record_layout(),
            records: self.records.len(),
            publics: &self.publics,
            public_outs: &self.public_outs,
            statement: &self.digest,
        }
    }
}

fn lift_chunks(h: usize) -> [usize; LIFT_CHUNKS] {
    let third = h / 3;
    [h - 2 * third, third, third]
}

// ---------------------------------------------------------------------------------------------
// The witness table

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WitnessError {
    /// `‖z‖_∞ ≥ γ1 - β`.
    ZNorm,
    /// More than `ω` hint bits.
    HintWeight,
    /// The recomputed `c̃` differs from the statement's.
    CTilde,
    Shape,
}

#[inline]
fn set_bit(bits: &mut [u64], x: usize, v: bool) {
    bits[x >> 6] = (bits[x >> 6] & !(1 << (x & 63))) | ((v as u64) << (x & 63));
}

#[inline]
fn bit_at(bits: &[u64], x: usize) -> bool {
    (bits[x >> 6] >> (x & 63)) & 1 == 1
}

fn put_word(bits: &mut [u64], at: usize, enc: u64, width: usize) {
    for k in 0..width {
        set_bit(bits, at + k, (enc >> k) & 1 == 1);
    }
}

fn read_word(bits: &[u64], at: usize, w: &[u64]) -> i64 {
    w.iter().enumerate().filter(|&(k, _)| bit_at(bits, at + k)).map(|(_, &x)| x as i64).sum()
}

/// One `UseHint` cell for `(w', h)` (Lean `hintCell_complete`); returns `w1`.
fn put_cell(bits: &mut [u64], at: usize, wp: i64, h: bool) -> i64 {
    let two_g2 = 2 * GAMMA2;
    let mut r0 = wp % two_g2;
    if r0 > GAMMA2 {
        r0 -= two_g2;
    }
    let big_r = (wp - r0) / two_g2;
    let s = (r0 > 0) as i64;
    let lo = r0 - 1 + GAMMA2 - GAMMA2 * s;
    let (dp, dm) = ((h && s == 1) as i64, (h && s == 0) as i64);
    let d0 = 1 - dp - dm;
    let w1 = use_hint(h, wp);
    // `R = w1 - δ + 16 ω`, `δ = δ+ - δ-`.
    let omega = big_r + dp - dm - w1;
    debug_assert_eq!(omega % 16, 0);
    let (op, om) = ((omega == 16) as i64, (omega == -16) as i64);
    let (a, b) = (s - dp, 1 - s - dm);
    debug_assert!((0..=1).contains(&a) && (0..=1).contains(&b) && (0..GAMMA2).contains(&lo));
    debug_assert_eq!(wp, two_g2 * (w1 - dp + dm + 16 * op - 16 * om) + GAMMA2 * s + lo + 1 - GAMMA2);
    put_word(bits, at + WP_OFF, tw_encode(WP_MAX, wp as u64), 23);
    put_word(bits, at + LO_OFF, tw_encode(L_MAX, lo as u64), 18);
    for (off, v) in [(DP, dp), (DM, dm), (D0, d0), (OP, op), (OM, om), (S_BIT, s), (A_BIT, a), (B_BIT, b)] {
        set_bit(bits, at + off, v == 1);
    }
    w1
}

/// The honest table of the batch for the signatures' `(z, h)` (the `c̃` of each signature must be
/// the statement's).
pub fn witness_table(st: &Statement, sigs: &[Signature]) -> Result<Vec<u64>, WitnessError> {
    if sigs.len() != st.len() {
        return Err(WitnessError::Shape);
    }
    let mut bits = vec![0u64; (st.len() << RECORD_VARS) / 64];
    for (t, (rec, sig)) in st.records.iter().zip(sigs).enumerate() {
        if sig.c_tilde != rec.c_tilde {
            return Err(WitnessError::CTilde);
        }
        let base = t << RECORD_VARS;
        let bits = &mut bits[base / 64..(base + (1 << RECORD_VARS)) / 64];
        if !mldsa65::z_norm_ok(&sig.z) {
            return Err(WitnessError::ZNorm);
        }
        let weight: usize = sig.h.iter().flatten().filter(|&&b| b).count();
        if weight > OMEGA {
            return Err(WitnessError::HintWeight);
        }
        let w_approx = mldsa65::w_approx(&rec.a_hat, &rec.pk.t1, &rec.c, &sig.z);
        let mut w1 = vec![[0u8; N]; K];
        for r in 0..K {
            for j in 0..N {
                w1[r][j] = put_cell(bits, HINT_AT + CELL * (N * r + j), w_approx[r][j], sig.h[r][j]) as u8;
            }
        }
        for s in 0..L {
            for i in 0..N {
                let zp = (sig.z[s][i] as i64 + SIGMA) as u64;
                put_word(bits, Z_AT + Z_BITS * (N * s + i), tw_encode(Z_MAX, zp), Z_BITS);
            }
        }
        put_word(bits, SLACK_AT, tw_encode(SLACK_MAX, (OMEGA - weight) as u64), SLACK_BITS);
        // The sponge: chaining outputs and the absorbed `w1Encode(w1)`.
        let w1enc = mldsa65::w1_encode(&w1);
        for (i, byte) in w1enc.iter().enumerate() {
            for b in 0..8 {
                set_bit(bits, W1_AT + 8 * i + b, (byte >> b) & 1 == 1);
            }
        }
        let msg = padded_message(&rec.mu, &w1enc);
        let mut state = [0u64; 25];
        for k in 0..CHAIN {
            let blk = block_state(&msg[136 * k..136 * (k + 1)]);
            state.iter_mut().zip(blk).for_each(|(a, b)| *a ^= b);
            keccak_f(&mut state);
            for j in 0..STATE_BITS {
                let v = (state[j / 64] >> (j % 64)) & 1 == 1;
                if k + 1 < CHAIN {
                    set_bit(bits, 1600 * k + j, v);
                } else if j >= CT_BITS {
                    set_bit(bits, OUT_LAST + j - CT_BITS, v);
                }
            }
        }
        if block_state(&rec.c_tilde)[..6] != state[..6] {
            return Err(WitnessError::CTilde);
        }
    }
    Ok(bits)
}

// ---------------------------------------------------------------------------------------------
// The module equation

/// `NTT^T v`: `(NTT^T v)[i] = Σ_j v[j] NTT[j][i]`, from `NTT^{-1}`: `256 (g_0, -g_255, …, -g_1)`.
fn ntt_t(v: &Poly) -> Poly {
    let mut g = *v;
    mldsa65::ntt_inv(&mut g);
    core::array::from_fn(|i| if i == 0 { 256 * g[0] % Q } else { (Q - 256 * g[N - i] % Q) % Q })
}

/// The challenges `β[rep][r][j]` in `[0, q)`, rejection-sampled from 23-bit transcript words.
fn draw_beta(t: &mut BinTranscript) -> Vec<[Poly; K]> {
    (0..REPS)
        .map(|_| {
            core::array::from_fn(|_| {
                core::array::from_fn(|_| loop {
                    let v = (WordChannel::draw_word(t) & ((1 << 23) - 1)) as i64;
                    if v < Q {
                        break v;
                    }
                })
            })
        })
        .collect()
}

/// The weights of one record's module equations.
struct Cong {
    /// `W_w[rep][r]`, shared by every record.
    ww: Vec<[Poly; K]>,
    /// `W_z[rep][s]`.
    wz: Vec<[Poly; L]>,
    /// `K_c[rep] = Σ β ĉ t̂ mod q`.
    kc: Vec<i64>,
}

fn shared_ww(beta: &[[Poly; K]]) -> Vec<[Poly; K]> {
    beta.iter().map(|b| core::array::from_fn(|r| ntt_t(&b[r]))).collect()
}

fn record_cong(rec: &PublicRecord, beta: &[[Poly; K]], ww: &[[Poly; K]]) -> Cong {
    let mut wz = Vec::with_capacity(REPS);
    let mut kc = Vec::with_capacity(REPS);
    for b in beta {
        wz.push(core::array::from_fn(|s| {
            let acc: Poly = core::array::from_fn(|j| (0..K).fold(0, |a, r| (a + b[r][j] * rec.a_hat[r][s][j]) % Q));
            let n = ntt_t(&acc);
            core::array::from_fn(|i| (Q - n[i]) % Q)
        }));
        kc.push((0..K).fold(0, |a, r| (0..N).fold(a, |a, j| (a + b[r][j] * rec.c_hat[j] % Q * rec.t_hat[r][j]) % Q)));
    }
    Cong { ww: ww.to_vec(), wz, kc }
}

/// `S = Σ W_w w' + Σ W_z z + K_c` from the committed words, and its quotient by `q`
/// (`(S - r) / q` with `r = S mod q`; the honest `r` is zero).
fn quotients(bits: &[u64], records: usize, congs: &[Cong]) -> Vec<i64> {
    let mut out = vec![0i64; records * REPS];
    par::for_each_aligned_chunk_mut(&mut out, REPS, 1, |off, part| {
        for (n, qs) in part.chunks_exact_mut(REPS).enumerate() {
            record_quotients(bits, off / REPS + n, &congs[off / REPS + n], qs);
        }
    });
    out
}

/// One record's quotients into `qs` (`REPS` entries).
fn record_quotients(bits: &[u64], t: usize, c: &Cong, qs: &mut [i64]) {
    let w = weights();
    let base = t << RECORD_VARS;
    let wp: Vec<i128> = (0..K * N).map(|k| read_word(bits, base + HINT_AT + CELL * k + WP_OFF, &w.wp) as i128).collect();
    let z: Vec<i128> =
        (0..L * N).map(|m| read_word(bits, base + Z_AT + Z_BITS * m, &w.z) as i128 - SIGMA as i128).collect();
    for (rep, q) in qs.iter_mut().enumerate() {
        let mut s = c.kc[rep] as i128;
        for r in 0..K {
            for i in 0..N {
                s += c.ww[rep][r][i] as i128 * wp[N * r + i];
            }
        }
        for sx in 0..L {
            for i in 0..N {
                s += c.wz[rep][sx][i] as i128 * z[N * sx + i];
            }
        }
        *q = s.div_euclid(Q as i128) as i64;
    }
}

// ---------------------------------------------------------------------------------------------
// The batched linear form

#[inline]
fn fp_i(x: i128) -> Fp {
    let p = dsig_field::fp::P as i128;
    Fp::new(x.rem_euclid(p) as u64)
}

#[inline]
fn scale(e: Ext5, c: i128) -> Ext5 {
    e * Ext5::from(fp_i(c))
}

/// The combined weight `λ` of every word of one record: the sum over the record's identities of
/// `α^m` times the word's coefficient in identity `m`.
struct RecordLambda {
    w1: Vec<Ext5>,
    z: Vec<Ext5>,
    wp: Vec<Ext5>,
    lo: Vec<Ext5>,
    /// `[DP, DM, D0, OP, OM, S, A, B]` per cell.
    flags: Vec<[Ext5; 8]>,
    slack: Ext5,
}

/// Identity `m` of a record: `m < 1536` the `UseHint` equation of cell `m`, then `δ+ + δ- + δ0 = 1`,
/// `s - δ+ - a = 0`, `s + δ- + b = 1` (three blocks of 1,536), the hint weight
/// (`M_HINT`), and the module equations (`M_HINT + 1 + rep`).
fn record_lambda(a: &[Ext5], c: &Cong) -> RecordLambda {
    let (g2, cells) = (GAMMA2 as i128, K * N);
    let mut flags = vec![[Ext5::ZERO; 8]; cells];
    let mut wp = vec![Ext5::ZERO; cells];
    let mut w1 = vec![Ext5::ZERO; cells];
    let mut lo = vec![Ext5::ZERO; cells];
    let ah = a[M_HINT];
    for k in 0..cells {
        let (e1, e2, e3, e4) = (a[k], a[cells + k], a[2 * cells + k], a[3 * cells + k]);
        let (r, i) = (k / N, k % N);
        wp[k] = (0..REPS).fold(e1, |acc, rep| acc + scale(a[M_HINT + 1 + rep], c.ww[rep][r][i] as i128));
        w1[k] = scale(e1, -2 * g2);
        lo[k] = -e1;
        flags[k] = [
            scale(e1, 2 * g2) + e2 - e3 + ah,
            scale(e1, -2 * g2) + e2 + e4 + ah,
            e2,
            scale(e1, -32 * g2),
            scale(e1, 32 * g2),
            scale(e1, -g2) + e3 + e4,
            -e3,
            e4,
        ];
    }
    let z = (0..L * N)
        .map(|m| (0..REPS).fold(Ext5::ZERO, |acc, rep| acc + scale(a[M_HINT + 1 + rep], c.wz[rep][m / N][m % N] as i128)))
        .collect();
    RecordLambda { w1, z, wp, lo, flags, slack: ah }
}

/// `Σ_m α^m rhs_m` of one record.
fn record_rhs(a: &[Ext5], c: &Cong, quotients: &[i64], shared: Ext5) -> Ext5 {
    let mut acc = shared;
    for rep in 0..REPS {
        let sum_wz: i128 = c.wz[rep].iter().flatten().map(|&x| x as i128).sum();
        let rhs = Q as i128 * quotients[rep] as i128 - c.kc[rep] as i128 + SIGMA as i128 * sum_wz;
        acc += scale(a[M_HINT + 1 + rep], rhs);
    }
    acc
}

/// The record-independent part of the right-hand sides: `Σ_k [α^k (1 - γ2) + α^(1536 + k) +
/// α^(4608 + k)] + 55 α^6144`.
fn shared_rhs(a: &[Ext5]) -> Ext5 {
    let cells = K * N;
    let mut acc = scale(a[M_HINT], OMEGA as i128);
    for k in 0..cells {
        acc += scale(a[k], 1 - GAMMA2 as i128) + a[cells + k] + a[3 * cells + k];
    }
    acc
}

/// The cells of a record and their top weights, word by word, in a fixed order the λ follow.
fn for_each_word(lam: &RecordLambda, mut f: impl FnMut(usize, &[u64], Ext5)) {
    let w = weights();
    const ONE: [u64; 1] = [1];
    const BIN4: [u64; 4] = [1, 2, 4, 8];
    for k in 0..K * N {
        f(W1_AT + 4 * k, &BIN4, lam.w1[k]);
        let at = HINT_AT + CELL * k;
        f(at + WP_OFF, &w.wp, lam.wp[k]);
        f(at + LO_OFF, &w.lo, lam.lo[k]);
        for (o, off) in [DP, DM, D0, OP, OM, S_BIT, A_BIT, B_BIT].into_iter().enumerate() {
            f(at + off, &ONE, lam.flags[k][o]);
        }
    }
    for m in 0..L * N {
        f(Z_AT + Z_BITS * m, &w.z, lam.z[m]);
    }
    f(SLACK_AT, &w.slack, lam.slack);
}

/// `W = lift(ξ) + Σ_t (α^IDENTITIES)^t Σ_m α^m coefficients_m`.
struct MlDsaForm {
    num_vars: usize,
    lift: HashLift,
    xi: Ext5,
    alpha: Ext5,
    /// `λ` of every record, already scaled by `(α^IDENTITIES)^t`.
    lambdas: Vec<RecordLambda>,
}

impl MlDsaForm {
    fn new(num_vars: usize, lift: HashLift, xi: Ext5, alpha: Ext5, a: &[Ext5], congs: &[Cong], step: Ext5) -> Self {
        let lambdas = par::map_range(congs.len(), 1, |t| {
            let f = pow(step, t as u64);
            let scaled: Vec<Ext5> = a.iter().map(|&x| x * f).collect();
            record_lambda(&scaled, &congs[t])
        });
        Self { num_vars, lift, xi, alpha, lambdas }
    }
}

fn pow(mut b: Ext5, mut e: u64) -> Ext5 {
    let mut r = Ext5::ONE;
    while e > 0 {
        if e & 1 == 1 {
            r *= b;
        }
        b *= b;
        e >>= 1;
    }
    r
}

fn alpha_powers(alpha: Ext5) -> (Vec<Ext5>, Ext5) {
    let mut a = Vec::with_capacity(IDENTITIES);
    let mut p = Ext5::ONE;
    for _ in 0..IDENTITIES {
        a.push(p);
        p *= alpha;
    }
    (a, p)
}

impl LinearForm for MlDsaForm {
    fn num_weights(&self) -> usize {
        1 << self.num_vars
    }

    fn absorb<T: WordChannel>(&self, tr: &mut T) {
        tr.absorb_bytes(b"mldsa65-dovetail/form", &self.lift.descriptor());
        tr.absorb_field(b"mldsa65-dovetail/form-chals", &[self.xi, self.alpha]);
    }

    fn weights(&self) -> Vec<Ext5> {
        let mut w = vec![Ext5::ZERO; 1 << self.num_vars];
        self.lift.fill(&mut w);
        par::for_each_aligned_chunk_mut(&mut w, 1 << RECORD_VARS, 1, |off, part| {
            for (n, rec) in part.chunks_exact_mut(1 << RECORD_VARS).enumerate() {
                let lam = &self.lambdas[(off >> RECORD_VARS) + n];
                for_each_word(lam, |at, tw, l| {
                    for (k, &x) in tw.iter().enumerate() {
                        rec[at + k] += l * Ext5::from(Fp::new(x));
                    }
                });
            }
        });
        w
    }

    fn weight_at(&self, z: &[Ext5]) -> Ext5 {
        let lo = eq_table(&z[..RECORD_VARS]);
        let hi = eq_table(&z[RECORD_VARS..self.num_vars]);
        // `e_word = Σ_k tw_k eq_lo(cell_k)` is the same in every record.
        let mut evals = Vec::with_capacity(16 * K * N);
        for_each_word(&self.lambdas[0], |at, tw, _| {
            evals.push(tw.iter().enumerate().fold(Ext5::ZERO, |acc, (k, &x)| acc + lo[at + k] * Ext5::from(Fp::new(x))));
        });
        let parts = par::map_range(self.lambdas.len(), 1, |t| {
            let mut acc = Ext5::ZERO;
            let mut i = 0;
            for_each_word(&self.lambdas[t], |_, _, l| {
                acc += l * evals[i];
                i += 1;
            });
            acc * hi[t]
        });
        self.lift.weight_at(z) + parts.into_iter().fold(Ext5::ZERO, |a, b| a + b)
    }
}

// ---------------------------------------------------------------------------------------------
// Protocol

/// The aggregate: the Keccak GKR and claim reduction, the quotients of the module equations, the
/// lift polynomial `C'`, and one `OuterLab71` opening.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MlDsaBatchProof {
    pub gkr: GkrProof,
    pub reduction: ReductionProof,
    /// `Q[t][rep]`, `|Q| < 2^35`.
    pub quotients: Vec<i64>,
    pub c_prime: Vec<u64>,
    pub opening: OuterLab71Proof,
}

/// Bytes by part.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ProofBytes {
    pub gkr: usize,
    pub reduction: usize,
    /// Five bytes a quotient (36-bit two's complement, padded).
    pub quotients: usize,
    pub lift: usize,
    pub opening: usize,
}

impl ProofBytes {
    pub fn total(&self) -> usize {
        self.gkr + self.reduction + self.quotients + self.lift + self.opening
    }
}

impl MlDsaBatchProof {
    /// `len(gkr) ‖ gkr ‖ reduction ‖ quotients (5 bytes each, two's complement) ‖ C' (61 bits a
    /// coefficient) ‖ opening`.
    pub fn to_bytes(&self) -> Vec<u8> {
        let gkr = self.gkr.to_bytes();
        let mut out = Vec::with_capacity(self.bytes().total() + 4);
        out.extend_from_slice(&(gkr.len() as u32).to_le_bytes());
        out.extend_from_slice(&gkr);
        out.extend_from_slice(&self.reduction.to_bytes());
        for &q in &self.quotients {
            out.extend_from_slice(&(q as u64).to_le_bytes()[..5]);
        }
        let mut lift = vec![0u8; lift_wire_bytes::<TowerHash>()];
        for (i, &c) in self.c_prime.iter().enumerate() {
            for b in 0..61 {
                let bit = i * 61 + b;
                lift[bit / 8] |= (((c >> b) & 1) as u8) << (bit % 8);
            }
        }
        out.extend_from_slice(&lift);
        out.extend_from_slice(&self.opening.to_bytes());
        out
    }

    /// The proof of a batch of `records` signatures.
    pub fn from_bytes(params: &OuterLab71Params, records: usize, bytes: &[u8]) -> Option<Self> {
        let b = records.trailing_zeros() as usize;
        let n = u32::from_le_bytes(bytes.get(..4)?.try_into().ok()?) as usize;
        let mut rest = bytes.get(4..)?;
        let gkr = GkrProof::from_bytes(rest.get(..n)?)?;
        rest = &rest[n..];
        let red_len = 40 * (2 * b + 2 + 2 * RECORD_VARS + 1);
        let reduction = ReductionProof::from_bytes(rest.get(..red_len)?, 2, b, RECORD_VARS)?;
        rest = &rest[red_len..];
        let quotients = (0..records * REPS)
            .map(|i| {
                let mut w = [0u8; 8];
                w[..5].copy_from_slice(&rest[5 * i..5 * i + 5]);
                ((u64::from_le_bytes(w) << 24) as i64) >> 24
            })
            .collect::<Vec<_>>();
        rest = rest.get(5 * records * REPS..)?;
        let lb = lift_wire_bytes::<TowerHash>();
        let lift = rest.get(..lb)?;
        let c_prime = (0..dsig_lattice_pcs::dovetail_lift::lift_coeffs::<TowerHash>())
            .map(|i| (0..61).fold(0u64, |acc, bit| {
                let x = i * 61 + bit;
                acc | ((((lift[x / 8] >> (x % 8)) & 1) as u64) << bit)
            }))
            .collect();
        let opening = OuterLab71Proof::from_bytes(params, ColumnKind::Bit, &rest[lb..])?;
        Some(Self { gkr, reduction, quotients, c_prime, opening })
    }

    pub fn bytes(&self) -> ProofBytes {
        ProofBytes {
            gkr: self.gkr.to_bytes().len(),
            reduction: 40 * self.reduction.element_count(),
            quotients: 5 * self.quotients.len(),
            lift: lift_wire_bytes::<TowerHash>(),
            opening: self.opening.to_bytes().len(),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum MlDsaBatchError {
    Shape,
    Hash(KeccakDovetailError),
    /// A quotient outside `(-2^35, 2^35)`.
    Quotient,
    Lift(DovetailVerifyError),
    Opening(OuterLab71VerifyError),
}

/// The opening's parameters for a batch of `records` signatures.
pub fn params(records: usize, seed: [u8; 32]) -> Option<OuterLab71Params> {
    OuterLab71Params::setup_norm1(RECORD_VARS + records.trailing_zeros() as usize, seed)
}

fn draw_lift_chals(t: &mut BinTranscript, c_prime: &[u64]) -> (Ext5, Ext5) {
    let cf: Vec<Fp> = c_prime.iter().map(|&v| Fp::new(v)).collect();
    t.absorb_field(b"mldsa65-dovetail/lift", &cf);
    (WordChannel::challenge::<Ext5>(t), WordChannel::challenge::<Ext5>(t))
}

fn absorb_quotients(t: &mut BinTranscript, qs: &[i64]) {
    let words: Vec<u64> = qs.iter().map(|&q| q as u64).collect();
    WordChannel::absorb_words(t, b"mldsa65-dovetail/quotients", &words);
}

/// Commit `bits` (from [`witness_table`]) and prove the statement. The quotients are read off the
/// committed words.
pub fn prove_table(
    params: &OuterLab71Params,
    st: &Statement,
    bits: &[u64],
    blinder_seed: [u8; 32],
    t: &mut BinTranscript,
) -> Result<(OuterLab71Commitment, MlDsaBatchProof), ProveError> {
    let nv = st.num_vars();
    if params.shape.num_vars != nv || bits.len() << 6 != 1 << nv {
        return Err(ProveError::Shape);
    }
    let state = commit_bits_packed(params, bits, blinder_seed);
    let hb = st.hash_batch();
    let (gkr, reduction, r_h) = prove_hash(&state.root, bits, &hb, t);
    let beta = draw_beta(t);
    let ww = shared_ww(&beta);
    let congs: Vec<Cong> = par::map_range(st.len(), 1, |i| record_cong(&st.records[i], &beta, &ww));
    let qs = quotients(bits, st.len(), &congs);
    absorb_quotients(t, &qs);
    let r_h: Vec<TowerHash> = r_h.into_iter().map(TowerHash).collect();
    let chunks = lift_chunks(nv);
    let c_prime = lift_poly_chunks(chunks, &r_h, bits);
    let (xi, alpha) = draw_lift_chals(t, &c_prime);
    let (a, step) = alpha_powers(alpha);
    let form = MlDsaForm::new(nv, HashLift::new(chunks, &r_h, xi), xi, alpha, &a, &congs, step);
    let (_v, opening) = prove_open_linear(params, &state, &form, t)?;
    Ok((state.root, MlDsaBatchProof { gkr, reduction, quotients: qs, c_prime, opening }))
}

/// [`witness_table`] then [`prove_table`].
pub fn prove(
    params: &OuterLab71Params,
    st: &Statement,
    sigs: &[Signature],
    blinder_seed: [u8; 32],
    t: &mut BinTranscript,
) -> Result<(OuterLab71Commitment, MlDsaBatchProof), WitnessError> {
    let bits = witness_table(st, sigs)?;
    prove_table(params, st, &bits, blinder_seed, t).map_err(|_| WitnessError::Shape)
}

/// Verify the aggregate against the commitment `root`.
pub fn verify(
    params: &OuterLab71Params,
    root: &OuterLab71Commitment,
    st: &Statement,
    proof: &MlDsaBatchProof,
    t: &mut BinTranscript,
) -> Result<(), MlDsaBatchError> {
    let nv = st.num_vars();
    if st.is_empty() || params.shape.num_vars != nv || proof.quotients.len() != st.len() * REPS {
        return Err(MlDsaBatchError::Shape);
    }
    let hb = st.hash_batch();
    let (r_h, v_h) = verify_hash(root, &hb, &proof.gkr, &proof.reduction, t).map_err(MlDsaBatchError::Hash)?;
    check_lift(&proof.c_prime, TowerHash(v_h)).map_err(MlDsaBatchError::Lift)?;
    let beta = draw_beta(t);
    if proof.quotients.iter().any(|q| q.unsigned_abs() >= QUOTIENT_BOUND as u64) {
        return Err(MlDsaBatchError::Quotient);
    }
    absorb_quotients(t, &proof.quotients);
    let ww = shared_ww(&beta);
    let congs: Vec<Cong> = par::map_range(st.len(), 1, |i| record_cong(&st.records[i], &beta, &ww));
    let r_h: Vec<TowerHash> = r_h.into_iter().map(TowerHash).collect();
    let chunks = lift_chunks(nv);
    let (xi, alpha) = draw_lift_chals(t, &proof.c_prime);
    let (a, step) = alpha_powers(alpha);
    let shared = shared_rhs(&a);
    let mut rhs = Ext5::ZERO;
    let mut f = Ext5::ONE;
    for (i, c) in congs.iter().enumerate() {
        let scaled: Vec<Ext5> = a.iter().map(|&x| x * f).collect();
        rhs += record_rhs(&scaled, c, &proof.quotients[REPS * i..REPS * (i + 1)], shared * f);
        f *= step;
    }
    let form = MlDsaForm::new(nv, HashLift::new(chunks, &r_h, xi), xi, alpha, &a, &congs, step);
    let v = lift_eval(&proof.c_prime, xi) + rhs;
    verify_open_linear(params, root, &form, v, ColumnKind::Bit, None, &proof.opening, t).map_err(MlDsaBatchError::Opening)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ml_dsa::{ExpandedSigningKey, MlDsa65, Seed};

    const CTX: &[u8] = b"dsig/mldsa65-dovetail/test";

    fn signed(records: usize, seed: u8) -> (Statement, Vec<Signature>, Vec<(Vec<u8>, Vec<u8>, Vec<u8>)>) {
        let mut recs = Vec::new();
        let mut sigs = Vec::new();
        let mut raw = Vec::new();
        for i in 0..records {
            let sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([seed.wrapping_add(i as u8); 32]));
            let pk = sk.verifying_key().encode().as_slice().to_vec();
            let msg = format!("record {i} of batch {seed}").into_bytes();
            let sig = sk.sign_deterministic(&msg, CTX).expect("context fits").encode().as_slice().to_vec();
            assert!(mldsa65::verify(&pk, &msg, CTX, &sig));
            let m_prime = mldsa65::format_message(&msg, CTX).unwrap();
            let s = Signature::from_bytes(&sig).unwrap();
            recs.push(PublicRecord::new(&pk, &m_prime, s.c_tilde).expect("two SampleInBall blocks suffice"));
            sigs.push(s);
            raw.push((pk, m_prime, sig));
        }
        (Statement::new(recs), sigs, raw)
    }

    fn run(st: &Statement, bits: &[u64], params: &OuterLab71Params) -> Result<(), MlDsaBatchError> {
        let (root, proof) = prove_table(params, st, bits, [7; 32], &mut BinTranscript::new(b"mldsa-dt")).unwrap();
        verify(params, &root, st, &proof, &mut BinTranscript::new(b"mldsa-dt"))
    }

    #[test]
    fn ntt_transpose_and_cells() {
        let mut v: Poly = core::array::from_fn(|i| (i as i64 * 7919 + 13) % Q);
        v[5] = Q - 1;
        let nt = ntt_t(&v);
        for i in [0usize, 1, 2, 77, 255] {
            let mut e = [0i64; N];
            e[i] = 1;
            mldsa65::ntt(&mut e);
            let direct = (0..N).fold(0, |acc, j| (acc + v[j] * e[j]) % Q);
            assert_eq!(nt[i], direct, "column {i}");
        }
        // Every boundary of `UseHint` round-trips through a cell.
        for wp in [0, 1, GAMMA2, GAMMA2 + 1, 31 * GAMMA2, 31 * GAMMA2 + 1, Q - 2, Q - 1, 2 * GAMMA2 * 15 + 3] {
            for h in [false, true] {
                let mut cell = vec![0u64; 1];
                let w1 = put_cell(&mut cell, 0, wp, h);
                assert_eq!(w1, use_hint(h, wp));
                assert_eq!(read_word(&cell, WP_OFF, &weights().wp), wp);
            }
        }
    }

    #[test]
    fn mldsa65_batch_completeness_and_refusals() {
        let (st, sigs, raw) = signed(2, 3);
        let params = params(2, [0x61; 32]).unwrap();
        let bits = witness_table(&st, &sigs).unwrap();
        run(&st, &bits, &params).unwrap();

        // One `w1` bit flipped (the hash and the `UseHint` equation both read it).
        let mut bad = bits.clone();
        let x = W1_AT + 77;
        let v = !bit_at(&bad, x);
        set_bit(&mut bad, x, v);
        assert!(run(&st, &bad, &params).is_err());

        // One `z` bit flipped (the module equation).
        let mut bad = bits.clone();
        let x = (1 << RECORD_VARS) + Z_AT + 3;
        let v = !bit_at(&bad, x);
        set_bit(&mut bad, x, v);
        assert!(matches!(run(&st, &bad, &params), Err(MlDsaBatchError::Opening(_))));

        // One hint flag moved (`δ0 → δ+` without touching `w'`).
        let mut bad = bits.clone();
        let at = HINT_AT + CELL * 9;
        let (d0, dp) = (bit_at(&bad, at + D0), bit_at(&bad, at + DP));
        set_bit(&mut bad, at + D0, dp);
        set_bit(&mut bad, at + DP, d0);
        assert!(matches!(run(&st, &bad, &params), Err(MlDsaBatchError::Opening(_))));

        // The hint slack one too high (`Σ h + slack = 56`).
        let total: usize = sigs[0].h.iter().flatten().filter(|&&b| b).count();
        assert!(total > 0);
        let mut bad = bits.clone();
        put_word(&mut bad, SLACK_AT, tw_encode(SLACK_MAX, (OMEGA - total + 1) as u64), SLACK_BITS);
        assert!(matches!(run(&st, &bad, &params), Err(MlDsaBatchError::Opening(_))));

        // A wrong `c̃` in the statement (one bit) and a wrong message (`μ`).
        let (pk, m_prime, _) = &raw[0];
        let mut ct = st.records[0].c_tilde;
        ct[5] ^= 1 << 3;
        if let Some(r0) = PublicRecord::new(pk, m_prime, ct) {
            let st_bad = Statement::new(vec![r0, st.records[1].clone()]);
            assert!(run(&st_bad, &bits, &params).is_err());
        }
        let mut m2 = m_prime.clone();
        m2.push(0);
        let st_bad = Statement::new(vec![PublicRecord::new(pk, &m2, st.records[0].c_tilde).unwrap(), st.records[1].clone()]);
        assert!(run(&st_bad, &bits, &params).is_err());

        // The wire encoding round-trips; a quotient one off is refused.
        let (root, mut proof) = prove_table(&params, &st, &bits, [7; 32], &mut BinTranscript::new(b"mldsa-dt")).unwrap();
        let wire = proof.to_bytes();
        assert_eq!(wire.len(), proof.bytes().total() + 4);
        assert_eq!(MlDsaBatchProof::from_bytes(&params, 2, &wire).as_ref(), Some(&proof));
        proof.quotients[3] += 1;
        assert!(verify(&params, &root, &st, &proof, &mut BinTranscript::new(b"mldsa-dt")).is_err());

        // The honest builder refuses `‖z‖_∞ = γ1 - β` and 56 hints.
        let mut s = sigs[0].clone();
        s.z[0][0] = (GAMMA1 - BETA) as i32;
        assert_eq!(witness_table(&st, &[s, sigs[1].clone()]), Err(WitnessError::ZNorm));
        let mut s = sigs[0].clone();
        let mut need = OMEGA + 1 - total;
        'fill: for p in s.h.iter_mut() {
            for b in p.iter_mut() {
                if need == 0 {
                    break 'fill;
                }
                if !*b {
                    *b = true;
                    need -= 1;
                }
            }
        }
        assert_eq!(witness_table(&st, &[s, sigs[1].clone()]), Err(WitnessError::HintWeight));
    }
}
