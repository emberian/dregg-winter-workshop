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
//!
//! # What the verifier computes
//!
//! Record `t` carries the factor `(α^IDENTITIES)^t`, and every weight but the `z` weights is the
//! same in each record: the `UseHint` identities, the hint weight and `W_w = NTT^T β`. So the form
//! at the opening's point `(x, y)` is
//! `lift + (Σ_t eq(y, t) step^t) · S(x) + Σ_κ (Σ_{t of key κ} eq(y, t) step^t) · Z_κ(x)`: one pass
//! over a record's words for `S`, and per distinct key `κ` the inner products
//! `Z_κ = Σ_rep α^rep ⟨W_z^κ[rep], e_z(x)⟩` of its 1,280 `z` weights. The right-hand side needs
//! `K_c = Σ β ĉ t̂ = ⟨c, NTT^T(Σ_r β_r ∘ t̂_r)⟩ mod q` per record: 49 terms, since `c` has 49 nonzero
//! coefficients. A key's `Â`, `t̂` ([`KeyData`]) and its weights are computed once however many
//! records it signs.

use std::collections::HashMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Arc, OnceLock};
use std::time::Instant;

use dsig_binfield::BinTranscript;
use dsig_field::ext5::Ext5;
use dsig_field::fp::Fp;
use dsig_field::keccak::{State, keccak_f, shake256, shake256_parts};
use dsig_field::par;
use dsig_field::poly::eq_table;
use dsig_field::transcript::WordChannel;
use dsig_lattice_pcs::commit::commit_bits_packed;
pub use dsig_lattice_pcs::commit::OuterLab71Commitment;
use dsig_lattice_pcs::dovetail_lift::{
    DovetailVerifyError, HashLift, LIFT_CHUNKS, check_lift, lift_eval, lift_poly_chunks, lift_wire_bytes, pack_lift,
    unpack_lift,
};
use dsig_lattice_pcs::jl::ProveError;
use dsig_lattice_pcs::keccak_dovetail::{
    GkrProof, HashBatch, KeccakDovetailError, PermSlots, RecordLayout, ReductionProof, TowerHash, prove_hash,
    verify_hash,
};
use dsig_lattice_pcs::params::ColumnKind;
pub use dsig_lattice_pcs::ring71::SecurityTier;
pub use dsig_lattice_pcs::params::OuterLab71Params;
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

/// What a public key gives every record it signs: `tr`, `Â = ExpandA(ρ)` and `NTT(t1 2^13)`. Built
/// once per key; records, and batches, of one key share it.
#[derive(Debug)]
pub struct KeyData {
    pub pk: PublicKey,
    pub tr: [u8; 64],
    a_hat: Vec<[Poly; L]>,
    /// `NTT(t1_r 2^13 mod q)`.
    t_hat: Vec<Poly>,
}

impl KeyData {
    /// `None` for a malformed key.
    pub fn new(pk: &[u8]) -> Option<Arc<Self>> {
        let pk = PublicKey::from_bytes(pk)?;
        let mut tr = [0u8; 64];
        shake256(&pk.bytes, &mut tr);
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
        Some(Arc::new(Self { pk, tr, a_hat, t_hat }))
    }
}

/// One record's public data, computed by both sides from `(pk, M', c̃)`.
#[derive(Clone, Debug)]
pub struct PublicRecord {
    pub key: Arc<KeyData>,
    pub mu: [u8; 64],
    pub c_tilde: [u8; CTILDE_BYTES],
    /// `SampleInBall(c̃)` on two blocks.
    pub c: [i32; N],
}

impl PublicRecord {
    /// `None` for a malformed key or a `c̃` whose `SampleInBall` needs a third block (Lean
    /// `sampleInBall 2` is `none`, and `verifyDecoded 2` refuses).
    pub fn new(pk: &[u8], m_prime: &[u8], c_tilde: [u8; CTILDE_BYTES]) -> Option<Self> {
        Self::for_key(&KeyData::new(pk)?, m_prime, c_tilde)
    }

    /// [`Self::new`] for a key whose data is at hand.
    pub fn for_key(key: &Arc<KeyData>, m_prime: &[u8], c_tilde: [u8; CTILDE_BYTES]) -> Option<Self> {
        let c = mldsa65::sample_in_ball_blocks(&c_tilde, 2)?;
        let mut mu = [0u8; 64];
        shake256_parts(&[&key.tr, m_prime], &mut mu);
        Some(Self { key: key.clone(), mu, c_tilde, c })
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
    /// The distinct keys in order of first use, and the key of each record.
    keys: Vec<Arc<KeyData>>,
    key_of: Vec<u32>,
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
        // Records that share a `KeyData` are of one key; so are records whose key bytes agree.
        let mut keys: Vec<Arc<KeyData>> = Vec::new();
        let mut by_ptr: HashMap<*const KeyData, u32> = HashMap::new();
        let mut by_bytes: HashMap<&[u8], u32> = HashMap::new();
        let mut key_of = Vec::with_capacity(records.len());
        for r in &records {
            for k in 0..CHAIN {
                publics.push(r.public_input(k));
                public_outs.push(r.public_output(k));
            }
            parts.extend_from_slice(&[&r.key.tr[..], &r.mu[..], &r.c_tilde[..]]);
            let at = *by_ptr.entry(Arc::as_ptr(&r.key)).or_insert_with(|| {
                *by_bytes.entry(&r.key.pk.bytes[..]).or_insert_with(|| {
                    keys.push(r.key.clone());
                    keys.len() as u32 - 1
                })
            });
            key_of.push(at);
        }
        let mut digest = [0u8; 32];
        shake256_parts(&parts, &mut digest);
        Self { records, keys, key_of, publics, public_outs, digest }
    }

    /// How many distinct keys sign the batch.
    pub fn distinct_keys(&self) -> usize {
        self.keys.len()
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
        let w_approx = mldsa65::w_approx(&rec.key.a_hat, &rec.key.pk.t1, &rec.c, &sig.z);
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

/// The weights of one key's module equations, for the batch's `β`.
struct KeyCong {
    /// `W_z[rep][s] = -NTT^T(Σ_r β_r ∘ Â_rs)`, in `[0, q)`.
    wz: Vec<[Poly; L]>,
    /// `Σ_{s,i} W_z[rep][s][i]`.
    wz_sum: Vec<i128>,
    /// `V[rep] = NTT^T(Σ_r β_r ∘ t̂_r)`: a record's `K_c[rep]` is `⟨c, V[rep]⟩ mod q`.
    vt: Vec<Poly>,
}

/// `W_w[rep][r] = NTT^T β_r`, the same for every record.
fn shared_ww(beta: &[[Poly; K]]) -> Vec<[Poly; K]> {
    beta.iter().map(|b| core::array::from_fn(|r| ntt_t(&b[r]))).collect()
}

/// `Σ_r β_r ∘ col(r) mod q`: six products below `2^46` are summed before one reduction.
fn beta_dot<'a>(b: &[Poly; K], col: impl Fn(usize) -> &'a Poly) -> Poly {
    core::array::from_fn(|j| (0..K).map(|r| b[r][j] * col(r)[j]).sum::<i64>() % Q)
}

fn key_cong(key: &KeyData, beta: &[[Poly; K]]) -> KeyCong {
    let mut wz = Vec::with_capacity(REPS);
    let mut wz_sum = Vec::with_capacity(REPS);
    let mut vt = Vec::with_capacity(REPS);
    for b in beta {
        let w: [Poly; L] = core::array::from_fn(|s| {
            let n = ntt_t(&beta_dot(b, |r| &key.a_hat[r][s]));
            core::array::from_fn(|i| (Q - n[i]) % Q)
        });
        wz_sum.push(w.iter().flatten().map(|&x| x as i128).sum());
        wz.push(w);
        vt.push(ntt_t(&beta_dot(b, |r| &key.t_hat[r])));
    }
    KeyCong { wz, wz_sum, vt }
}

/// `K_c[rep] = Σ_{r,j} β_r[j] ĉ[j] t̂_r[j] mod q` of a record with challenge `c`, as `⟨c, V[rep]⟩`
/// (`⟨NTT c, u⟩ = ⟨c, NTT^T u⟩`): one term for each of the 49 nonzero coefficients of `c`.
fn record_kc(c: &[i32; N], key: &KeyCong) -> [i64; REPS] {
    core::array::from_fn(|rep| {
        c.iter().zip(&key.vt[rep]).filter(|(c, _)| **c != 0).map(|(&c, &v)| c as i64 * v).sum::<i64>().rem_euclid(Q)
    })
}

/// `S = Σ W_w w' + Σ W_z z + K_c` from the committed words, and its quotient by `q`
/// (`(S - r) / q` with `r = S mod q`; the honest `r` is zero).
fn quotients(bits: &[u64], st: &Statement, ww: &[[Poly; K]], keys: &[KeyCong]) -> Vec<i64> {
    let mut out = vec![0i64; st.len() * REPS];
    par::for_each_aligned_chunk_mut(&mut out, REPS, 1, |off, part| {
        for (n, qs) in part.chunks_exact_mut(REPS).enumerate() {
            let t = off / REPS + n;
            let key = &keys[st.key_of[t] as usize];
            record_quotients(bits, t, ww, key, &record_kc(&st.records[t].c, key), qs);
        }
    });
    out
}

/// One record's quotients into `qs` (`REPS` entries).
fn record_quotients(bits: &[u64], t: usize, ww: &[[Poly; K]], key: &KeyCong, kc: &[i64; REPS], qs: &mut [i64]) {
    let w = weights();
    let base = t << RECORD_VARS;
    let wp: Vec<i128> = (0..K * N).map(|k| read_word(bits, base + HINT_AT + CELL * k + WP_OFF, &w.wp) as i128).collect();
    let z: Vec<i128> =
        (0..L * N).map(|m| read_word(bits, base + Z_AT + Z_BITS * m, &w.z) as i128 - SIGMA as i128).collect();
    for (rep, q) in qs.iter_mut().enumerate() {
        let mut s = kc[rep] as i128;
        for r in 0..K {
            for i in 0..N {
                s += ww[rep][r][i] as i128 * wp[N * r + i];
            }
        }
        for sx in 0..L {
            for i in 0..N {
                s += key.wz[rep][sx][i] as i128 * z[N * sx + i];
            }
        }
        *q = s.div_euclid(Q as i128) as i64;
    }
}

// ---------------------------------------------------------------------------------------------
// The batched linear form

#[inline]
fn fp_i(x: i128) -> Fp {
    Fp::from_i128(x)
}

#[inline]
fn scale(e: Ext5, c: i128) -> Ext5 {
    e.mul_base(fp_i(c))
}

/// The combined weight `λ` of every word of a record but its `z` words: the sum over the record's
/// identities of `α^m` times the word's coefficient in identity `m`. The same in every record.
struct SharedLambda {
    w1: Vec<Ext5>,
    wp: Vec<Ext5>,
    lo: Vec<Ext5>,
    /// `[DP, DM, D0, OP, OM, S, A, B]` per cell.
    flags: Vec<[Ext5; 8]>,
    slack: Ext5,
}

/// Identity `m` of a record: `m < 1536` the `UseHint` equation of cell `m`, then `δ+ + δ- + δ0 = 1`,
/// `s - δ+ - a = 0`, `s + δ- + b = 1` (three blocks of 1,536), the hint weight
/// (`M_HINT`), and the module equations (`M_HINT + 1 + rep`).
fn shared_lambda(a: &[Ext5], ww: &[[Poly; K]]) -> SharedLambda {
    let (g2, cells) = (GAMMA2 as i128, K * N);
    let mut flags = vec![[Ext5::ZERO; 8]; cells];
    let mut wp = vec![Ext5::ZERO; cells];
    let mut w1 = vec![Ext5::ZERO; cells];
    let mut lo = vec![Ext5::ZERO; cells];
    let ah = a[M_HINT];
    for k in 0..cells {
        let (e1, e2, e3, e4) = (a[k], a[cells + k], a[2 * cells + k], a[3 * cells + k]);
        let (r, i) = (k / N, k % N);
        wp[k] = (0..REPS).fold(e1, |acc, rep| acc + scale(a[M_HINT + 1 + rep], ww[rep][r][i] as i128));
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
    SharedLambda { w1, wp, lo, flags, slack: ah }
}

/// The weights of one key's `z` words: `Σ_rep α^(M_HINT + 1 + rep) W_z[rep]`.
fn key_lambda_z(a_mod: &[Ext5; REPS], key: &KeyCong) -> Vec<Ext5> {
    (0..L * N)
        .map(|m| (0..REPS).fold(Ext5::ZERO, |acc, rep| acc + scale(a_mod[rep], key.wz[rep][m / N][m % N] as i128)))
        .collect()
}

/// `Σ_m w[m] e[m]` for integer weights in `[0, q)`: each limb's sum stays below `2^95`
/// (`1,280 · 2^23 · 2^61`) and is reduced once.
fn int_dot(w: &[Poly; L], e: &[Ext5]) -> Ext5 {
    let mut acc = [0u128; 5];
    for (&w, e) in w.iter().flatten().zip(e) {
        for (a, x) in acc.iter_mut().zip(e.0) {
            *a += w as u128 * x.value() as u128;
        }
    }
    Ext5(acc.map(Fp::from_u128))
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

/// The words of a record other than `z` and their top weights, word by word.
fn for_each_shared_word(lam: &SharedLambda, mut f: impl FnMut(usize, &[u64], Ext5)) {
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
    f(SLACK_AT, &w.slack, lam.slack);
}

/// `W = lift(ξ) + Σ_t (α^IDENTITIES)^t Σ_m α^m coefficients_m`, kept as its factors: the shared `λ`,
/// each record's power, and each key's `z` weights.
struct MlDsaForm<'a> {
    num_vars: usize,
    lift: HashLift,
    xi: Ext5,
    alpha: Ext5,
    /// `α^(M_HINT + 1 + rep)`.
    a_mod: [Ext5; REPS],
    shared: SharedLambda,
    /// `(α^IDENTITIES)^t`.
    steps: Vec<Ext5>,
    keys: &'a [KeyCong],
    key_of: &'a [u32],
    /// Nanoseconds the last [`LinearForm::weight_at`] took.
    weight_ns: AtomicU64,
}

/// The powers `α^m` of the identities, each record's power `(α^IDENTITIES)^t`, and the powers of
/// the module equations.
struct Powers {
    a: Vec<Ext5>,
    steps: Vec<Ext5>,
    a_mod: [Ext5; REPS],
}

fn powers(alpha: Ext5, records: usize) -> Powers {
    let mut a = Vec::with_capacity(IDENTITIES);
    let mut p = Ext5::ONE;
    for _ in 0..IDENTITIES {
        a.push(p);
        p *= alpha;
    }
    let mut steps = Vec::with_capacity(records);
    let mut f = Ext5::ONE;
    for _ in 0..records {
        steps.push(f);
        f *= p;
    }
    let a_mod = core::array::from_fn(|rep| a[M_HINT + 1 + rep]);
    Powers { a, steps, a_mod }
}

impl<'a> MlDsaForm<'a> {
    fn new(st: &'a Statement, lift: HashLift, xi: Ext5, alpha: Ext5, pw: Powers, ww: &[[Poly; K]], keys: &'a [KeyCong]) -> Self {
        let shared = shared_lambda(&pw.a, ww);
        Self {
            num_vars: st.num_vars(),
            lift,
            xi,
            alpha,
            a_mod: pw.a_mod,
            shared,
            steps: pw.steps,
            keys,
            key_of: &st.key_of,
            weight_ns: AtomicU64::new(0),
        }
    }
}

impl LinearForm for MlDsaForm<'_> {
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
        let key_z: Vec<Vec<Ext5>> = self.keys.iter().map(|k| key_lambda_z(&self.a_mod, k)).collect();
        let zw = &weights().z;
        par::for_each_aligned_chunk_mut(&mut w, 1 << RECORD_VARS, 1, |off, part| {
            for (n, rec) in part.chunks_exact_mut(1 << RECORD_VARS).enumerate() {
                let t = (off >> RECORD_VARS) + n;
                let f = self.steps[t];
                let mut put = |at: usize, tw: &[u64], l: Ext5| {
                    let l = l * f;
                    for (k, &x) in tw.iter().enumerate() {
                        rec[at + k] += l.mul_base(Fp::new(x));
                    }
                };
                for_each_shared_word(&self.shared, &mut put);
                for (m, &l) in key_z[self.key_of[t] as usize].iter().enumerate() {
                    put(Z_AT + Z_BITS * m, zw, l);
                }
            }
        });
        w
    }

    fn weight_at(&self, z: &[Ext5]) -> Ext5 {
        let start = Instant::now();
        // `eq(x, cell) = eq6[cell mod 64] · eq11[cell / 64]`: a word lies in one or two 64-cell
        // blocks, and its part in a block is an inner product with `eq6` alone.
        let eq6 = eq_table(&z[..6]);
        let eq11 = eq_table(&z[6..RECORD_VARS]);
        let hi = eq_table(&z[RECORD_VARS..self.num_vars]);
        // `Σ_k tw[k] eq6[o + k]`, the limbs summed before one reduction (`23 · 2^23 · 2^61 < 2^89`).
        let inner = |o: usize, tw: &[u64]| {
            let mut acc = [0u128; 5];
            for (e, &x) in eq6[o..o + tw.len()].iter().zip(tw) {
                for (a, limb) in acc.iter_mut().zip(e.0) {
                    *a += x as u128 * limb.value() as u128;
                }
            }
            Ext5(acc.map(Fp::from_u128))
        };
        let pieces = |at: usize, tw: &[u64], f: &mut dyn FnMut(usize, Ext5)| {
            let (block, o) = (at >> 6, at & 63);
            let n0 = tw.len().min(64 - o);
            f(block, inner(o, &tw[..n0]));
            if n0 < tw.len() {
                f(block + 1, inner(0, &tw[n0..]));
            }
        };
        // The shared words, summed by block: `S = Σ_block eq11[block] Σ_pieces λ · inner`.
        let mut by_block = vec![Ext5::ZERO; eq11.len()];
        for_each_shared_word(&self.shared, |at, tw, l| pieces(at, tw, &mut |block, v| by_block[block] += l * v));
        let shared = by_block.iter().zip(&eq11).fold(Ext5::ZERO, |acc, (&s, &e)| acc + s * e);
        // `e_z[m] = Σ_k tw_k eq(x, cell_k)` of each `z` word, the same in every record.
        let zw = &weights().z;
        let e_z: Vec<Ext5> = (0..L * N)
            .map(|m| {
                let mut e = Ext5::ZERO;
                pieces(Z_AT + Z_BITS * m, zw, &mut |block, v| e += eq11[block] * v);
                e
            })
            .collect();
        // What the records of each key weigh at the point, and all records together.
        let mut by_key = vec![Ext5::ZERO; self.keys.len()];
        let mut all = Ext5::ZERO;
        for (t, &f) in self.steps.iter().enumerate() {
            let x = hi[t] * f;
            by_key[self.key_of[t] as usize] += x;
            all += x;
        }
        let keyed = par::map_range(self.keys.len(), 8, |k| {
            let key = &self.keys[k];
            by_key[k] * (0..REPS).fold(Ext5::ZERO, |acc, rep| acc + self.a_mod[rep] * int_dot(&key.wz[rep], &e_z))
        });
        let v = self.lift.weight_at(z) + all * shared + keyed.into_iter().fold(Ext5::ZERO, |a, b| a + b);
        self.weight_ns.store(start.elapsed().as_nanos() as u64, Ordering::Relaxed);
        v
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
        out.extend_from_slice(&pack_lift(&self.c_prime));
        out.extend_from_slice(&self.opening.to_bytes());
        out
    }

    /// The proof of a batch of `records` signatures; `None` for bytes [`Self::to_bytes`] does not
    /// write for that many records.
    pub fn from_bytes(params: &OuterLab71Params, records: usize, bytes: &[u8]) -> Option<Self> {
        if !records.is_power_of_two() {
            return None;
        }
        let b = records.trailing_zeros() as usize;
        let n = u32::from_le_bytes(bytes.get(..4)?.try_into().ok()?) as usize;
        let mut rest = bytes.get(4..)?;
        let gkr = GkrProof::from_bytes(rest.get(..n)?)?;
        rest = &rest[n..];
        let red_len = 40 * (2 * b + 2 + 2 * RECORD_VARS + 1);
        let reduction = ReductionProof::from_bytes(rest.get(..red_len)?, 2, b, RECORD_VARS)?;
        rest = &rest[red_len..];
        let (packed, rest) = rest.split_at_checked(records.checked_mul(5 * REPS)?)?;
        let quotients = packed
            .chunks_exact(5)
            .map(|c| {
                let mut w = [0u8; 8];
                w[..5].copy_from_slice(c);
                ((u64::from_le_bytes(w) << 24) as i64) >> 24
            })
            .collect();
        let (lift, rest) = rest.split_at_checked(lift_wire_bytes::<TowerHash>())?;
        let c_prime = unpack_lift::<TowerHash>(lift)?;
        let opening = OuterLab71Proof::from_bytes(params, ColumnKind::Bit, rest)?;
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

/// The opening's parameters for a batch of `records` signatures, at `tier`. The aggregate is as
/// strong as this opening: ML-DSA-65 itself is NIST category 3, and a batch opened at
/// [`SecurityTier::Everyday80`] is an 80-bit-class statement about it.
pub fn params(records: usize, tier: SecurityTier, seed: [u8; 32]) -> Option<OuterLab71Params> {
    OuterLab71Params::setup_norm1_for_tier(RECORD_VARS + records.trailing_zeros() as usize, tier, seed)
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
    let keys: Vec<KeyCong> = par::map_range(st.keys.len(), 1, |i| key_cong(&st.keys[i], &beta));
    let qs = quotients(bits, st, &ww, &keys);
    absorb_quotients(t, &qs);
    let r_h: Vec<TowerHash> = r_h.into_iter().map(TowerHash).collect();
    let chunks = lift_chunks(nv);
    let c_prime = lift_poly_chunks(chunks, &r_h, bits);
    let (xi, alpha) = draw_lift_chals(t, &c_prime);
    let form = MlDsaForm::new(st, HashLift::new(chunks, &r_h, xi), xi, alpha, powers(alpha, st.len()), &ww, &keys);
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

/// Milliseconds of the verifier's parts ([`verify_timed`]).
#[derive(Clone, Copy, Debug, Default)]
pub struct VerifyTimes {
    /// The Keccak GKR, the claim reduction and the lift's checks.
    pub hash: f64,
    /// `β`, `NTT^T β` and each distinct key's weights.
    pub keys: f64,
    /// The identities' powers, the shared weights and the right-hand side.
    pub form: f64,
    /// The form at the opening's point.
    pub weight_at: f64,
    /// The opening, without the form's evaluation.
    pub opening: f64,
}

/// Verify the aggregate against the commitment `root`.
pub fn verify(
    params: &OuterLab71Params,
    root: &OuterLab71Commitment,
    st: &Statement,
    proof: &MlDsaBatchProof,
    t: &mut BinTranscript,
) -> Result<(), MlDsaBatchError> {
    verify_timed(params, root, st, proof, t).map(|_| ())
}

/// [`verify`], with the time each part took.
pub fn verify_timed(
    params: &OuterLab71Params,
    root: &OuterLab71Commitment,
    st: &Statement,
    proof: &MlDsaBatchProof,
    t: &mut BinTranscript,
) -> Result<VerifyTimes, MlDsaBatchError> {
    let nv = st.num_vars();
    if st.is_empty() || params.shape.num_vars != nv || proof.quotients.len() != st.len() * REPS {
        return Err(MlDsaBatchError::Shape);
    }
    let mut times = VerifyTimes::default();
    let mut clock = Instant::now();
    let mut lap = |slot: &mut f64| {
        *slot = clock.elapsed().as_secs_f64() * 1e3;
        clock = Instant::now();
    };
    let hb = st.hash_batch();
    let (r_h, v_h) = verify_hash(root, &hb, &proof.gkr, &proof.reduction, t).map_err(MlDsaBatchError::Hash)?;
    check_lift(&proof.c_prime, TowerHash(v_h)).map_err(MlDsaBatchError::Lift)?;
    lap(&mut times.hash);
    let beta = draw_beta(t);
    if proof.quotients.iter().any(|q| q.unsigned_abs() >= QUOTIENT_BOUND as u64) {
        return Err(MlDsaBatchError::Quotient);
    }
    absorb_quotients(t, &proof.quotients);
    let ww = shared_ww(&beta);
    let keys: Vec<KeyCong> = par::map_range(st.keys.len(), 1, |i| key_cong(&st.keys[i], &beta));
    lap(&mut times.keys);
    let r_h: Vec<TowerHash> = r_h.into_iter().map(TowerHash).collect();
    let chunks = lift_chunks(nv);
    let (xi, alpha) = draw_lift_chals(t, &proof.c_prime);
    let pw = powers(alpha, st.len());
    // `Σ_t step^t (shared + Σ_rep α^rep (q Q - K_c + σ Σ W_z))`.
    let mut all = Ext5::ZERO;
    let mut by_rep = [Ext5::ZERO; REPS];
    for (i, rec) in st.records.iter().enumerate() {
        let key = &keys[st.key_of[i] as usize];
        let kc = record_kc(&rec.c, key);
        all += pw.steps[i];
        for rep in 0..REPS {
            let rhs = Q as i128 * proof.quotients[REPS * i + rep] as i128 - kc[rep] as i128 + SIGMA as i128 * key.wz_sum[rep];
            by_rep[rep] += scale(pw.steps[i], rhs);
        }
    }
    let rhs = (0..REPS).fold(shared_rhs(&pw.a) * all, |acc, rep| acc + pw.a_mod[rep] * by_rep[rep]);
    let form = MlDsaForm::new(st, HashLift::new(chunks, &r_h, xi), xi, alpha, pw, &ww, &keys);
    let v = lift_eval(&proof.c_prime, xi) + rhs;
    lap(&mut times.form);
    verify_open_linear(params, root, &form, v, ColumnKind::Bit, None, &proof.opening, t).map_err(MlDsaBatchError::Opening)?;
    lap(&mut times.opening);
    times.weight_at = form.weight_ns.load(Ordering::Relaxed) as f64 / 1e6;
    times.opening -= times.weight_at;
    Ok(times)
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

    /// Four records of two keys in the order `A B B A`, each key's data built once.
    fn signed_shared(seed: u8) -> (Statement, Vec<Signature>) {
        let keys: Vec<_> = (0..2u8)
            .map(|i| {
                let sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([seed.wrapping_add(i); 32]));
                let pk = sk.verifying_key().encode().as_slice().to_vec();
                (sk, KeyData::new(&pk).unwrap(), pk)
            })
            .collect();
        let mut recs = Vec::new();
        let mut sigs = Vec::new();
        for (i, k) in [0usize, 1, 1, 0].into_iter().enumerate() {
            let (sk, key, pk) = &keys[k];
            let msg = format!("call {i} of wallet {seed}").into_bytes();
            let sig = sk.sign_deterministic(&msg, CTX).expect("context fits").encode().as_slice().to_vec();
            assert!(mldsa65::verify(pk, &msg, CTX, &sig));
            let s = Signature::from_bytes(&sig).unwrap();
            recs.push(PublicRecord::for_key(key, &mldsa65::format_message(&msg, CTX).unwrap(), s.c_tilde).unwrap());
            sigs.push(s);
        }
        (Statement::new(recs), sigs)
    }

    #[test]
    fn form_at_a_point_is_the_mle_of_its_weights() {
        use dsig_field::poly::mle_eval;
        let (st, _) = signed_shared(40);
        assert_eq!((st.len(), st.distinct_keys()), (4, 2));
        let mut t = BinTranscript::new(b"mldsa-dt/form");
        let beta = draw_beta(&mut t);
        let ww = shared_ww(&beta);
        let keys: Vec<KeyCong> = st.keys.iter().map(|k| key_cong(k, &beta)).collect();
        let nv = st.num_vars();
        let r_h: Vec<TowerHash> = (0..nv).map(|_| TowerHash(t.challenge_ext())).collect();
        let (xi, alpha) = (WordChannel::challenge::<Ext5>(&mut t), WordChannel::challenge::<Ext5>(&mut t));
        let form = MlDsaForm::new(&st, HashLift::new(lift_chunks(nv), &r_h, xi), xi, alpha, powers(alpha, st.len()), &ww, &keys);
        let dense = form.weights();
        for _ in 0..3 {
            let z: Vec<Ext5> = (0..nv).map(|_| WordChannel::challenge::<Ext5>(&mut t)).collect();
            assert_eq!(form.weight_at(&z), mle_eval(&dense, &z));
        }
        // The dense table against the identities, cell by cell: record `t` scales `α^m` by
        // `step^t`, and its `z` weights are its own key's.
        let pw = powers(alpha, st.len());
        let lift_only = {
            let mut w = vec![Ext5::ZERO; 1 << nv];
            HashLift::new(lift_chunks(nv), &r_h, xi).fill(&mut w);
            w
        };
        let tw = weights();
        for rec in 0..st.len() {
            let (base, f) = (rec << RECORD_VARS, pw.steps[rec]);
            let key = key_cong(&st.records[rec].key, &beta);
            for (s, i, bit) in [(0usize, 0usize, 0usize), (2, 17, 5), (4, 255, 19)] {
                let cell = base + Z_AT + Z_BITS * (N * s + i) + bit;
                let lam = (0..REPS).fold(Ext5::ZERO, |acc, rep| acc + scale(pw.a_mod[rep] * f, key.wz[rep][s][i] as i128));
                assert_eq!(dense[cell] - lift_only[cell], lam.mul_base(Fp::new(tw.z[bit])), "z {rec} {s} {i} {bit}");
            }
            for (k, bit) in [(0usize, 0usize), (700, 22), (1535, 9)] {
                let (r, i) = (k / N, k % N);
                let cell = base + HINT_AT + CELL * k + WP_OFF + bit;
                let lam = (0..REPS).fold(pw.a[k] * f, |acc, rep| acc + scale(pw.a_mod[rep] * f, ww[rep][r][i] as i128));
                assert_eq!(dense[cell] - lift_only[cell], lam.mul_base(Fp::new(tw.wp[bit])), "w' {rec} {k} {bit}");
                // `δ+`: `2γ2` in the `UseHint` equation, `1` in the flag sum, `-1` in `s = δ+ + a`, `1` in the hint weight.
                let cells = K * N;
                let dp = scale(pw.a[k], 2 * GAMMA2 as i128) + pw.a[cells + k] - pw.a[2 * cells + k] + pw.a[M_HINT];
                assert_eq!(dense[base + HINT_AT + CELL * k + DP] - lift_only[base + HINT_AT + CELL * k + DP], dp * f);
            }
        }
        // `K_c` through the challenge's 49 coefficients is `Σ β ĉ t̂ mod q`.
        for rec in &st.records {
            let key = key_cong(&rec.key, &beta);
            let mut c_hat: Poly = core::array::from_fn(|i| (rec.c[i] as i64).rem_euclid(Q));
            mldsa65::ntt(&mut c_hat);
            for (rep, b) in beta.iter().enumerate() {
                let direct =
                    (0..K).fold(0, |a, r| (0..N).fold(a, |a, j| (a + b[r][j] * c_hat[j] % Q * rec.key.t_hat[r][j]) % Q));
                assert_eq!(record_kc(&rec.c, &key)[rep], direct);
            }
        }
    }

    #[test]
    fn records_of_shared_keys_are_accepted_and_bound() {
        let (st, sigs) = signed_shared(50);
        let params = params(4, SecurityTier::Everyday80, [0x62; 32]).unwrap();
        let bits = witness_table(&st, &sigs).unwrap();
        run(&st, &bits, &params).unwrap();

        // One `z` bit of the second record of key `B`.
        let mut bad = bits.clone();
        let x = (2 << RECORD_VARS) + Z_AT + Z_BITS * 300 + 2;
        let v = !bit_at(&bad, x);
        set_bit(&mut bad, x, v);
        assert!(matches!(run(&st, &bad, &params), Err(MlDsaBatchError::Opening(_))));

        // The same table under a statement that gives record 3 to key `B` (its `μ` and `c̃` stay).
        let r = &st.records;
        let other = PublicRecord { key: r[1].key.clone(), ..r[3].clone() };
        let st_bad = Statement::new(vec![r[0].clone(), r[1].clone(), r[2].clone(), other]);
        assert_eq!(st_bad.distinct_keys(), 2);
        assert!(run(&st_bad, &bits, &params).is_err());

        // A proof for `A B B A` does not verify for the records in another order.
        let (root, proof) = prove_table(&params, &st, &bits, [7; 32], &mut BinTranscript::new(b"mldsa-dt")).unwrap();
        let swapped = Statement::new(vec![r[1].clone(), r[0].clone(), r[2].clone(), r[3].clone()]);
        assert!(verify(&params, &root, &swapped, &proof, &mut BinTranscript::new(b"mldsa-dt")).is_err());
        verify(&params, &root, &st, &proof, &mut BinTranscript::new(b"mldsa-dt")).unwrap();
    }

    #[test]
    fn mldsa65_batch_completeness_and_refusals() {
        let (st, sigs, raw) = signed(2, 3);
        let params = params(2, SecurityTier::Everyday80, [0x61; 32]).unwrap();
        let bits = witness_table(&st, &sigs).unwrap();
        run(&st, &bits, &params).unwrap();

        // The same batch at `Standard128`: accepted there, and a proof made at one tier is
        // refused by the receiver at the other.
        let strong = super::params(2, SecurityTier::Standard128, [0x61; 32]).unwrap();
        run(&st, &bits, &strong).unwrap();
        for (made, other) in [(&params, &strong), (&strong, &params)] {
            let (root, proof) = prove_table(made, &st, &bits, [7; 32], &mut BinTranscript::new(b"mldsa-dt")).unwrap();
            verify(made, &root, &st, &proof, &mut BinTranscript::new(b"mldsa-dt")).unwrap();
            assert!(MlDsaBatchProof::from_bytes(other, st.len(), &proof.to_bytes()).is_none());
            assert!(verify(other, &root, &st, &proof, &mut BinTranscript::new(b"mldsa-dt")).is_err());
        }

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
        let r0 = (0..8)
            .find_map(|b| {
                let mut ct = st.records[0].c_tilde;
                ct[5] ^= 1 << b;
                PublicRecord::new(pk, m_prime, ct)
            })
            .expect("one of eight challenges is sampled from two blocks");
        let st_bad = Statement::new(vec![r0, st.records[1].clone()]);
        assert!(run(&st_bad, &bits, &params).is_err());
        let mut m2 = m_prime.clone();
        m2.push(0);
        let st_bad = Statement::new(vec![PublicRecord::new(pk, &m2, st.records[0].c_tilde).unwrap(), st.records[1].clone()]);
        assert!(run(&st_bad, &bits, &params).is_err());

        // The wire encoding round-trips; a quotient one off is refused.
        let (root, mut proof) = prove_table(&params, &st, &bits, [7; 32], &mut BinTranscript::new(b"mldsa-dt")).unwrap();
        let wire = proof.to_bytes();
        assert_eq!(wire.len(), proof.bytes().total() + 4);
        assert_eq!(MlDsaBatchProof::from_bytes(&params, 2, &wire).as_ref(), Some(&proof));
        // Cut anywhere, extended, or read for another number of records, the bytes do not decode.
        let opening_at = wire.len() - proof.bytes().opening;
        for n in (0..opening_at).step_by(97).chain(opening_at - 200..wire.len()) {
            assert_eq!(MlDsaBatchProof::from_bytes(&params, 2, &wire[..n]), None, "{n} bytes");
        }
        assert_eq!(MlDsaBatchProof::from_bytes(&params, 2, &[&wire[..], &[0]].concat()), None);
        for records in [0, 1, 3, 4, 1 << 60, 1 << 63] {
            assert_eq!(MlDsaBatchProof::from_bytes(&params, records, &wire), None, "{records} records");
        }
        // The padding after the last lift coefficient is zero.
        let mut padded = wire.clone();
        padded[opening_at - 1] |= 0x80;
        assert_eq!(MlDsaBatchProof::from_bytes(&params, 2, &padded), None);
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
