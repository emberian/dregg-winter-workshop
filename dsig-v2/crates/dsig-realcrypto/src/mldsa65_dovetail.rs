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

use dsig_binfield::clmul::clmul_u64;
use dsig_binfield::{BinExt, BinTranscript};
use dsig_field::ext5::{EXT_BYTES, Ext5};
use dsig_field::fp::Fp;
use dsig_field::keccak::{State, keccak_f, shake256, shake256_parts};
use dsig_field::par;
use dsig_field::poly::eq_table;
use dsig_field::transcript::WordChannel;
use dsig_lattice_pcs::commit::{OuterLab71ProverState, commit_bits_packed};
pub use dsig_lattice_pcs::commit::OuterLab71Commitment;
use dsig_lattice_pcs::dovetail_lift::{
    DovetailVerifyError, HashLift, LIFT_CHUNKS, check_lift, lift_eval, lift_poly_chunks, lift_wire_bytes, pack_lift,
    unpack_lift,
};
use dsig_lattice_pcs::jl::ProveError;
use dsig_lattice_pcs::keccak_dovetail::{
    GkrProof, HashBatch, KeccakDovetailError, PermSlots, RecordClaim, RecordLayout, ReductionProof, TowerHash,
    prove_hash, prove_hash_with_extra, verify_hash, verify_hash_with_extra,
};
use dsig_lattice_pcs::params::ColumnKind;
pub use dsig_lattice_pcs::ring71::SecurityTier;
pub use dsig_lattice_pcs::params::OuterLab71Params;
use dsig_lattice_pcs::prover::{LinearForm, OuterLab71Proof, prove_open_linear};
use dsig_lattice_pcs::verifier::{OuterLab71VerifyError, verify_open_linear};

use crate::mldsa65::{
    self, BETA, CTILDE_BYTES, GAMMA1, GAMMA2, K, L, N, OMEGA, PublicKey, Q, Signature, TAU, W1_BYTES, use_hint,
};
use crate::mldsa65_link::mac_challenges;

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
        #[cfg(not(all(target_arch = "wasm32", target_os = "unknown")))]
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
        #[cfg(not(all(target_arch = "wasm32", target_os = "unknown")))]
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

// ---------------------------------------------------------------------------------------------
// Hidden-Digest Linked Presentation (`DovetailLinked`)

/// Protocol domain tag for single-record hidden-digest `ML-DSA-65` Dovetail proofs linked via
/// 3-repetition `GF(2^128)` `MacLink` (`panzk-passkey/mac/v2`).
pub const DOVETAIL_LINKED_PROTOCOL: &[u8] = b"dsig-realcrypto/mldsa65-dovetail-linked/v1";
const DOVETAIL_LINKED_WIRE_MAGIC: &[u8; 5] = b"MLDT1";
/// Maximum FIPS 204 context length (`|ctx| <= 37`) so `tr (64 B) || [0, |ctx|] || ctx || e (32 B)`
/// fits inside one 136-byte `SHAKE256` rate block (`64 + 2 + 37 + 32 + 1 = 136`).
pub const MAX_DOVETAIL_CTX_LEN: usize = 37;
pub const LINK_BLOCKS: usize = 6;
pub const LINK_REPS: usize = 3;
pub const LINK_MAC_BITS: usize = 128 * LINK_REPS;

const LINK_E_AT: usize = SLACK_AT + SLACK_BITS;
const LINK_MU_AT: usize = LINK_E_AT + 256;
const LINK_MASK_AT: usize = LINK_MU_AT + MU_BITS;
const LINK_PERM0_TAIL_AT: usize = LINK_MASK_AT + LINK_MAC_BITS;
const _: () = assert!(LINK_PERM0_TAIL_AT + (STATE_BITS - MU_BITS) <= 1 << RECORD_VARS);

#[inline]
fn gf128_mul_link(a: u128, b: u128) -> u128 {
    let (a0, a1, b0, b1) = (a as u64, (a >> 64) as u64, b as u64, (b >> 64) as u64);
    let (p0, p2) = (clmul_u64(a0, b0), clmul_u64(a1, b1));
    let pm = clmul_u64(a0 ^ a1, b0 ^ b1) ^ p0 ^ p2;
    let (lo, hi) = (p0 ^ (pm << 64), p2 ^ (pm >> 64));
    let r = hi ^ (hi >> 121) ^ (hi >> 126) ^ (hi >> 127);
    lo ^ r ^ (r << 1) ^ (r << 2) ^ (r << 7)
}

fn be32_to_lsb_u128s(bytes: &[u8; 32]) -> [u128; 2] {
    let pack = |offset: usize| -> u128 {
        let mut out = 0u128;
        for k in 0..128 {
            let idx = offset + k;
            if (bytes[31 - idx / 8] >> (idx % 8)) & 1 == 1 {
                out |= 1u128 << k;
            }
        }
        out
    };
    [pack(0), pack(128)]
}

/// Cached `OuterLab71Params` for 1-record (`2^17`-bit) [`DovetailLinked`] presentations at `tier`.
pub fn linked_params(tier: SecurityTier) -> &'static OuterLab71Params {
    static EVERYDAY80: OnceLock<OuterLab71Params> = OnceLock::new();
    static STANDARD128: OnceLock<OuterLab71Params> = OnceLock::new();
    let slot = match tier {
        SecurityTier::Everyday80 => &EVERYDAY80,
        SecurityTier::Standard128 => &STANDARD128,
    };
    slot.get_or_init(|| {
        let mut seed = [0u8; 32];
        shake256_parts(
            &[b"dsig-realcrypto/mldsa65-dovetail-linked/crs/v1", &[tier as u8]],
            &mut seed,
        );
        params(1, tier, seed).expect("1-record OuterLab71 setup succeeds")
    })
}

fn linked_digest32_layout(ctx_len: usize) -> RecordLayout {
    debug_assert!(ctx_len <= MAX_DOVETAIL_CTX_LEN);
    let e_bit_start = 8 * (64 + 2 + ctx_len);
    let e_bit_end = e_bit_start + 256;
    let mut perms = Vec::with_capacity(1 + CHAIN);

    // Permutation 0: `mu = SHAKE256(tr (64 B) || [0, |ctx|] || ctx || e (32 B), 64)`.
    let p0_in: Vec<Vec<u32>> = (0..STATE_BITS)
        .map(|j| {
            if (e_bit_start..e_bit_end).contains(&j) {
                let rel = j - e_bit_start;
                let (byte_t, bit_b) = (rel / 8, rel % 8);
                vec![(LINK_E_AT + 8 * (31 - byte_t) + bit_b) as u32]
            } else {
                Vec::new()
            }
        })
        .collect();
    let p0_out: Vec<Option<u32>> = (0..STATE_BITS)
        .map(|j| {
            if j < MU_BITS {
                Some((LINK_MU_AT + j) as u32)
            } else {
                Some((LINK_PERM0_TAIL_AT + j - MU_BITS) as u32)
            }
        })
        .collect();
    perms.push(PermSlots { out_cells: p0_out, in_cells: p0_in });

    // Permutations 1..=7: `c_tilde = SHAKE256(mu || w1Encode(w1), 48)` with `mu` read from `LINK_MU_AT`.
    for k in 0..CHAIN {
        let in_cells = (0..STATE_BITS)
            .map(|j| {
                let mut v = Vec::new();
                if k > 0 {
                    v.push((1600 * (k - 1) + j) as u32);
                }
                if j < RATE_BITS {
                    let m = RATE_BITS * k + j;
                    if m < MU_BITS {
                        v.push((LINK_MU_AT + m) as u32);
                    } else if (MU_BITS..MU_BITS + W1_BITS).contains(&m) {
                        v.push((W1_AT + m - MU_BITS) as u32);
                    }
                }
                v
            })
            .collect();
        if k + 1 < CHAIN {
            perms.push(PermSlots::stored((1600 * k) as u32, in_cells));
        } else {
            let out_cells = (0..STATE_BITS)
                .map(|j| (j >= CT_BITS).then(|| (OUT_LAST + j - CT_BITS) as u32))
                .collect();
            perms.push(PermSlots { out_cells, in_cells });
        }
    }
    RecordLayout { record_vars: RECORD_VARS, perms }
}

fn linked_public_states(
    key: &KeyData,
    ctx: &[u8],
    c_tilde: &[u8; CTILDE_BYTES],
) -> ([State; 1 + CHAIN], [State; 1 + CHAIN]) {
    let mut blk0 = [0u8; 136];
    blk0[..64].copy_from_slice(&key.tr);
    blk0[64] = 0;
    blk0[65] = ctx.len() as u8;
    blk0[66..66 + ctx.len()].copy_from_slice(ctx);
    let pad_at = 66 + ctx.len() + 32;
    blk0[pad_at] ^= 0x1F;
    blk0[135] ^= 0x80;

    let mut publics = [[0u64; 25]; 1 + CHAIN];
    publics[0] = block_state(&blk0);
    let pad_tail = padded_message(&[0u8; 64], &[0u8; W1_BYTES]);
    publics[CHAIN] = block_state(&pad_tail[136 * (CHAIN - 1)..136 * CHAIN]);

    let mut public_outs = [[0u64; 25]; 1 + CHAIN];
    public_outs[CHAIN] = block_state(c_tilde);
    (publics, public_outs)
}

fn linked_statement_digest(
    tier: SecurityTier,
    key: &KeyData,
    ctx: &[u8],
    prefix_pair: &([u8; 32], [u8; 32]),
    c_tilde: &[u8; CTILDE_BYTES],
) -> [u8; 32] {
    let ctx_len = [ctx.len() as u8];
    let tier_tag = [tier as u8];
    let mut digest = [0u8; 32];
    shake256_parts(
        &[
            DOVETAIL_LINKED_PROTOCOL,
            &tier_tag,
            &key.tr,
            &ctx_len,
            ctx,
            &prefix_pair.0,
            &prefix_pair.1,
            c_tilde,
        ],
        &mut digest,
    );
    digest
}

fn build_mac_record_claim(
    prefix_blocks: &[u128; 4],
    a: &[[u128; LINK_BLOCKS]; LINK_REPS],
    macs: &[u128; LINK_REPS],
    zeta: BinExt,
) -> RecordClaim {
    let mut weights_z = Vec::with_capacity(LINK_MAC_BITS);
    let mut cur = BinExt::ONE;
    for _ in 0..LINK_MAC_BITS {
        weights_z.push(cur);
        cur = cur * zeta;
    }
    let mut g = vec![BinExt::ZERO; 1 << RECORD_VARS];
    let mut rhs = BinExt::ZERO;
    for r in 0..LINK_REPS {
        let pub_part = (0..4).fold(0u128, |acc, j| acc ^ gf128_mul_link(a[r][j], prefix_blocks[j]));
        let target = macs[r] ^ pub_part;
        for t_bit in 0..128 {
            let i = 128 * r + t_bit;
            g[LINK_MASK_AT + i] += weights_z[i];
            if (target >> t_bit) & 1 == 1 {
                rhs += weights_z[i];
            }
        }
        for e_half in 0..2 {
            let mut p = a[r][4 + e_half];
            for k in 0..128 {
                let cell = LINK_E_AT + 128 * e_half + k;
                let mut rem = p;
                while rem != 0 {
                    let t_bit = rem.trailing_zeros() as usize;
                    g[cell] += weights_z[128 * r + t_bit];
                    rem &= rem - 1;
                }
                p = gf128_mul_link(p, 2);
            }
        }
    }
    RecordClaim { rho: Vec::new(), g, value: rhs }
}

fn absorb_macs(t: &mut BinTranscript, macs: &[u128; LINK_REPS]) {
    let words: Vec<u64> = macs.iter().flat_map(|&m| [m as u64, (m >> 64) as u64]).collect();
    WordChannel::absorb_words(t, b"mldsa65-dovetail-linked/macs", &words);
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DovetailLinkedError {
    Key,
    ContextLength,
    Signature,
    Witness(WitnessError),
    Prove(ProveError),
    Batch(MlDsaBatchError),
    Codec,
}

/// Proof that a holder possesses a valid FIPS 204 `ML-DSA-65` signature by `pk` under `ctx` on a
/// hidden 32-byte credential digest `e`, linked via 3-repetition `GF(2^128)` `MacLink` over
/// `(prefix_pair.0, prefix_pair.1, e)`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DovetailLinkedProof {
    pub tier: SecurityTier,
    pub c_tilde: [u8; CTILDE_BYTES],
    pub root: OuterLab71Commitment,
    pub batch: MlDsaBatchProof,
}

impl DovetailLinkedProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let root_bytes = self.root.to_wire_bytes();
        let gkr_bytes = self.batch.gkr.to_bytes();
        let mut out = Vec::with_capacity(
            5 + 1 + CTILDE_BYTES + 4 + root_bytes.len() + 4 + self.batch.bytes().total(),
        );
        out.extend_from_slice(DOVETAIL_LINKED_WIRE_MAGIC);
        out.push(self.tier as u8);
        out.extend_from_slice(&self.c_tilde);
        out.extend_from_slice(&(root_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(&root_bytes);
        out.extend_from_slice(&(gkr_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(&gkr_bytes);
        out.extend_from_slice(&self.batch.reduction.to_bytes());
        for &q in &self.batch.quotients {
            out.extend_from_slice(&(q as u64).to_le_bytes()[..5]);
        }
        out.extend_from_slice(&pack_lift(&self.batch.c_prime));
        out.extend_from_slice(&self.batch.opening.to_bytes());
        out
    }

    pub fn from_bytes(expected_tier: SecurityTier, bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 6 + CTILDE_BYTES + 4 || &bytes[..5] != DOVETAIL_LINKED_WIRE_MAGIC {
            return None;
        }
        let tier = SecurityTier::from_u8(bytes[5])?;
        if tier != expected_tier {
            return None;
        }
        let c_tilde: [u8; CTILDE_BYTES] = bytes[6..6 + CTILDE_BYTES].try_into().ok()?;
        let mut rest = &bytes[6 + CTILDE_BYTES..];
        let params = linked_params(tier);
        let root_len = u32::from_le_bytes(rest.get(..4)?.try_into().ok()?) as usize;
        rest = &rest[4..];
        let root = OuterLab71Commitment::from_wire_bytes(params.b_ntt.len(), rest.get(..root_len)?)?;
        rest = &rest[root_len..];
        let gkr_len = u32::from_le_bytes(rest.get(..4)?.try_into().ok()?) as usize;
        rest = &rest[4..];
        let gkr = GkrProof::from_bytes(rest.get(..gkr_len)?)?;
        rest = &rest[gkr_len..];
        // 3 claims: GKR Output, GKR Input, and batched 384-bit GF(2^320) MacLink (`b = 0`).
        let red_len = 40 * (3 + 2 * RECORD_VARS + 1);
        let reduction = ReductionProof::from_bytes(rest.get(..red_len)?, 3, 0, RECORD_VARS)?;
        rest = &rest[red_len..];
        let (packed, rest) = rest.split_at_checked(5 * REPS)?;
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
        Some(Self {
            tier,
            c_tilde,
            root,
            batch: MlDsaBatchProof { gkr, reduction, quotients, c_prime, opening },
        })
    }
}

pub struct DovetailCommitted {
    tier: SecurityTier,
    params: &'static OuterLab71Params,
    st: Statement,
    rec_layout: RecordLayout,
    publics: [State; 1 + CHAIN],
    public_outs: [State; 1 + CHAIN],
    stmt_digest: [u8; 32],
    c_tilde: [u8; CTILDE_BYTES],
    prefix_blocks: [u128; 4],
    shared_blocks: [u128; LINK_BLOCKS],
    masks: [u128; LINK_REPS],
    bits: Vec<u64>,
    state: OuterLab71ProverState,
    transcript: BinTranscript,
}

pub struct DovetailPhase2 {
    inner: DovetailCommitted,
    a: [[u128; LINK_BLOCKS]; LINK_REPS],
    link_challenge: [u8; 40],
    macs: [u128; LINK_REPS],
}

pub struct DovetailLinked;

impl DovetailLinked {
    /// Phase 1: commit the `ML-DSA-65` witness on hidden 32-byte digest `e` under `(key, ctx)`
    /// together with the 384-bit `MacLink` one-time pad `masks`.
    pub fn commit_digest32(
        tier: SecurityTier,
        key: &Arc<KeyData>,
        ctx: &[u8],
        prefix_pair: &([u8; 32], [u8; 32]),
        e: &[u8; 32],
        sig_bytes: &[u8],
        masks: &[u128; LINK_REPS],
        blinder_seed: [u8; 32],
    ) -> Result<DovetailCommitted, DovetailLinkedError> {
        if ctx.len() > MAX_DOVETAIL_CTX_LEN {
            return Err(DovetailLinkedError::ContextLength);
        }
        let m_prime = mldsa65::format_message(e, ctx).ok_or(DovetailLinkedError::ContextLength)?;
        if !mldsa65::verify(&key.pk.bytes, e, ctx, sig_bytes) {
            return Err(DovetailLinkedError::Signature);
        }
        let sig = Signature::from_bytes(sig_bytes).ok_or(DovetailLinkedError::Signature)?;
        let pub_rec = PublicRecord::for_key(key, &m_prime, sig.c_tilde).ok_or(DovetailLinkedError::Signature)?;
        let c_tilde = sig.c_tilde;
        let st = Statement::new(vec![pub_rec]);
        let mut bits = witness_table(&st, &[sig]).map_err(DovetailLinkedError::Witness)?;

        // Populate hidden `e` (in `beBytesToLsbBits`), `mu` + perm-0 sponge tail, and `masks`.
        let [e_lo, e_hi] = be32_to_lsb_u128s(e);
        for k in 0..128 {
            set_bit(&mut bits, LINK_E_AT + k, (e_lo >> k) & 1 == 1);
            set_bit(&mut bits, LINK_E_AT + 128 + k, (e_hi >> k) & 1 == 1);
        }
        let (publics, public_outs) = linked_public_states(key, ctx, &c_tilde);
        let mut perm0_state = publics[0];
        let e_byte_off = 66 + ctx.len();
        for (t, &byte) in e.iter().enumerate() {
            let pos = e_byte_off + t;
            perm0_state[pos / 8] ^= (byte as u64) << (8 * (pos % 8));
        }
        keccak_f(&mut perm0_state);
        for j in 0..STATE_BITS {
            let v = (perm0_state[j / 64] >> (j % 64)) & 1 == 1;
            if j < MU_BITS {
                set_bit(&mut bits, LINK_MU_AT + j, v);
            } else {
                set_bit(&mut bits, LINK_PERM0_TAIL_AT + j - MU_BITS, v);
            }
        }
        for r in 0..LINK_REPS {
            for t_bit in 0..128 {
                set_bit(&mut bits, LINK_MASK_AT + 128 * r + t_bit, (masks[r] >> t_bit) & 1 == 1);
            }
        }

        let [p0_lo, p0_hi] = be32_to_lsb_u128s(&prefix_pair.0);
        let [p1_lo, p1_hi] = be32_to_lsb_u128s(&prefix_pair.1);
        let prefix_blocks = [p0_lo, p0_hi, p1_lo, p1_hi];
        let shared_blocks = [p0_lo, p0_hi, p1_lo, p1_hi, e_lo, e_hi];

        let params = linked_params(tier);
        let state = commit_bits_packed(params, &bits, blinder_seed);
        let stmt_digest = linked_statement_digest(tier, key, ctx, prefix_pair, &c_tilde);
        let rec_layout = linked_digest32_layout(ctx.len());

        let mut transcript = BinTranscript::new(DOVETAIL_LINKED_PROTOCOL);
        transcript.absorb_header(b"mldsa65-dovetail-linked/stmt", &stmt_digest);
        transcript.absorb_header(b"mldsa65-dovetail-linked/root", &state.root.to_wire_bytes());

        Ok(DovetailCommitted {
            tier,
            params,
            st,
            rec_layout,
            publics,
            public_outs,
            stmt_digest,
            c_tilde,
            prefix_blocks,
            shared_blocks,
            masks: *masks,
            bits,
            state,
            transcript,
        })
    }

    /// Verify a [`DovetailLinkedProof`] against `external_root` and `macs`, returning the joint
    /// 40-byte `link_challenge` under which the paired binary-spine circuit verifies `macs`.
    pub fn verify_digest32(
        tier: SecurityTier,
        key: &Arc<KeyData>,
        ctx: &[u8],
        prefix_pair: &([u8; 32], [u8; 32]),
        external_root: &[u8],
        macs: &[u128; LINK_REPS],
        proof: &DovetailLinkedProof,
    ) -> Result<[u8; 40], DovetailLinkedError> {
        if ctx.len() > MAX_DOVETAIL_CTX_LEN {
            return Err(DovetailLinkedError::ContextLength);
        }
        if proof.tier != tier || proof.batch.quotients.len() != REPS {
            return Err(DovetailLinkedError::Batch(MlDsaBatchError::Shape));
        }
        // `PublicRecord` only reads `c = SampleInBall(c_tilde)` and `key` during `MlDsaForm` / `record_kc`;
        // `mu` is committed in `LINK_MU_AT` and checked by permutation 0 -> permutation 1 in `HashBatch`.
        let dummy_rec = PublicRecord {
            key: key.clone(),
            mu: [0u8; 64],
            c_tilde: proof.c_tilde,
            c: mldsa65::sample_in_ball_blocks(&proof.c_tilde, 2).ok_or(DovetailLinkedError::Signature)?,
        };
        let st = Statement::new(vec![dummy_rec]);
        let params = linked_params(tier);
        let nv = st.num_vars();

        let stmt_digest = linked_statement_digest(tier, key, ctx, prefix_pair, &proof.c_tilde);
        let mut t = BinTranscript::new(DOVETAIL_LINKED_PROTOCOL);
        t.absorb_header(b"mldsa65-dovetail-linked/stmt", &stmt_digest);
        t.absorb_header(b"mldsa65-dovetail-linked/root", &proof.root.to_wire_bytes());
        t.absorb_header(b"mldsa65-dovetail-linked/external", external_root);
        let link_challenge = t.challenge_ext().to_bytes();
        let a = mac_challenges(&link_challenge);
        absorb_macs(&mut t, macs);
        let zeta = t.challenge_ext();

        let [p0_lo, p0_hi] = be32_to_lsb_u128s(&prefix_pair.0);
        let [p1_lo, p1_hi] = be32_to_lsb_u128s(&prefix_pair.1);
        let mac_claim = build_mac_record_claim(&[p0_lo, p0_hi, p1_lo, p1_hi], &a, macs, zeta);

        let rec_layout = linked_digest32_layout(ctx.len());
        let (publics, public_outs) = linked_public_states(key, ctx, &proof.c_tilde);
        let hb = HashBatch {
            rec: &rec_layout,
            records: 1,
            publics: &publics,
            public_outs: &public_outs,
            statement: &stmt_digest,
        };
        let (r_h, v_h) = verify_hash_with_extra(
            &proof.root,
            &hb,
            &proof.batch.gkr,
            &proof.batch.reduction,
            &mut t,
            &[mac_claim],
        )
        .map_err(|e| DovetailLinkedError::Batch(MlDsaBatchError::Hash(e)))?;
        check_lift(&proof.batch.c_prime, TowerHash(v_h))
            .map_err(|e| DovetailLinkedError::Batch(MlDsaBatchError::Lift(e)))?;

        let beta = draw_beta(&mut t);
        if proof.batch.quotients.iter().any(|q| q.unsigned_abs() >= QUOTIENT_BOUND as u64) {
            return Err(DovetailLinkedError::Batch(MlDsaBatchError::Quotient));
        }
        absorb_quotients(&mut t, &proof.batch.quotients);
        let ww = shared_ww(&beta);
        let keys = vec![key_cong(key, &beta)];
        let r_h: Vec<TowerHash> = r_h.into_iter().map(TowerHash).collect();
        let chunks = lift_chunks(nv);
        let (xi, alpha) = draw_lift_chals(&mut t, &proof.batch.c_prime);
        let pw = powers(alpha, 1);

        let kc = record_kc(&st.records[0].c, &keys[0]);
        let mut by_rep = [Ext5::ZERO; REPS];
        for rep in 0..REPS {
            let rhs = Q as i128 * proof.batch.quotients[rep] as i128 - kc[rep] as i128 + SIGMA as i128 * keys[0].wz_sum[rep];
            by_rep[rep] = scale(pw.steps[0], rhs);
        }
        let rhs = (0..REPS).fold(shared_rhs(&pw.a) * pw.steps[0], |acc, rep| acc + pw.a_mod[rep] * by_rep[rep]);
        let form = MlDsaForm::new(&st, HashLift::new(chunks, &r_h, xi), xi, alpha, pw, &ww, &keys);
        let v = lift_eval(&proof.batch.c_prime, xi) + rhs;
        verify_open_linear(params, &proof.root, &form, v, ColumnKind::Bit, None, &proof.batch.opening, &mut t)
            .map_err(|e| DovetailLinkedError::Batch(MlDsaBatchError::Opening(e)))?;
        Ok(link_challenge)
    }
}

impl DovetailCommitted {
    pub fn commitment_root_bytes(&self) -> Vec<u8> {
        self.state.root.to_wire_bytes()
    }

    /// Phase 2: bind the paired binary-spine commitment root (`external_root`), deriving the joint
    /// 40-byte `link_challenge` and 3×128-bit `MacLink` tags.
    pub fn draw_phase2(mut self, external_root: &[u8]) -> DovetailPhase2 {
        self.transcript.absorb_header(b"mldsa65-dovetail-linked/external", external_root);
        let link_challenge = self.transcript.challenge_ext().to_bytes();
        let a = mac_challenges(&link_challenge);
        let macs: [u128; LINK_REPS] = core::array::from_fn(|r| {
            a[r].iter()
                .zip(&self.shared_blocks)
                .fold(self.masks[r], |acc, (&aj, &xj)| acc ^ gf128_mul_link(aj, xj))
        });
        DovetailPhase2 { inner: self, a, link_challenge, macs }
    }
}

impl DovetailPhase2 {
    pub fn link_challenge(&self) -> [u8; 40] {
        self.link_challenge
    }

    pub fn macs(&self) -> &[u128; LINK_REPS] {
        &self.macs
    }

    /// Phase 3: run the 8-instance Keccak GKR + 3-claim `GF(2^320)` Dovetail reduction (folding the
    /// 384 `MacLink` equations) and open the single `OuterLab71` `FastBool` linear form.
    pub fn finish(mut self) -> Result<DovetailLinkedProof, DovetailLinkedError> {
        let nv = self.inner.st.num_vars();
        absorb_macs(&mut self.inner.transcript, &self.macs);
        let zeta = self.inner.transcript.challenge_ext();
        let mac_claim = build_mac_record_claim(&self.inner.prefix_blocks, &self.a, &self.macs, zeta);
        let hb = HashBatch {
            rec: &self.inner.rec_layout,
            records: 1,
            publics: &self.inner.publics,
            public_outs: &self.inner.public_outs,
            statement: &self.inner.stmt_digest,
        };
        let (gkr, reduction, r_h) = prove_hash_with_extra(
            &self.inner.state.root,
            &self.inner.bits,
            &hb,
            &mut self.inner.transcript,
            &[mac_claim],
        );
        let beta = draw_beta(&mut self.inner.transcript);
        let ww = shared_ww(&beta);
        let keys = vec![key_cong(&self.inner.st.keys[0], &beta)];
        let qs = quotients(&self.inner.bits, &self.inner.st, &ww, &keys);
        absorb_quotients(&mut self.inner.transcript, &qs);
        let r_h: Vec<TowerHash> = r_h.into_iter().map(TowerHash).collect();
        let chunks = lift_chunks(nv);
        let c_prime = lift_poly_chunks(chunks, &r_h, &self.inner.bits);
        let (xi, alpha) = draw_lift_chals(&mut self.inner.transcript, &c_prime);
        let form = MlDsaForm::new(
            &self.inner.st,
            HashLift::new(chunks, &r_h, xi),
            xi,
            alpha,
            powers(alpha, 1),
            &ww,
            &keys,
        );
        let (_v, opening) =
            prove_open_linear(self.inner.params, &self.inner.state, &form, &mut self.inner.transcript)
                .map_err(DovetailLinkedError::Prove)?;
        Ok(DovetailLinkedProof {
            tier: self.inner.tier,
            c_tilde: self.inner.c_tilde,
            root: self.inner.state.root,
            batch: MlDsaBatchProof { gkr, reduction, quotients: qs, c_prime, opening },
        })
    }
}

// ---------------------------------------------------------------------------------------------
// Blinded-Challenge Linked Presentation (`DovetailBlindLinked`, Lean `Dsig.Emit.MlDsaDovetailBlind`)
//
// Keeps `c_tilde`, `c = SampleInBall(c_tilde)`, and the 6 module quotients `Q[0..6]` off the wire
// in committed bit cells (`root` of `2^17` bits + `q_root` of `2^12` bits), pads both tables to
// exact public constant Hamming weights, and checks the `Cells.Ok` constraints via one 14-round
// degree-4 gate sum-check folded into the single `OuterLab71` linear opening.

/// Protocol domain tag for blinded-challenge `ML-DSA-65` Dovetail presentations (`MLDB1`).
pub const DOVETAIL_BLIND_PROTOCOL: &[u8] = b"dsig-realcrypto/mldsa65-dovetail-blind/v1";
const DOVETAIL_BLIND_WIRE_MAGIC: &[u8; 5] = b"MLDB1";

const BLIND_CANDS: usize = 128;
const BLIND_SIB_RATE_BITS: usize = RATE_BITS; // 1088 = 136 bytes
const BLIND_SIB_TAIL_BITS: usize = STATE_BITS - BLIND_SIB_RATE_BITS; // 512
const BLIND_TRI: usize = TAU * (TAU - 1) / 2; // 1176

const BLIND_CTILDE_AT: usize = LINK_PERM0_TAIL_AT + (STATE_BITS - MU_BITS); // 120,070
const BLIND_SIB_STREAM_AT: usize = BLIND_CTILDE_AT + CT_BITS; // 120,454
const BLIND_SIB_TAIL_AT: usize = BLIND_SIB_STREAM_AT + BLIND_SIB_RATE_BITS; // 121,542
const BLIND_ACC_AT: usize = BLIND_SIB_TAIL_AT + BLIND_SIB_TAIL_BITS; // 122,054
const BLIND_FIN_AT: usize = BLIND_ACC_AT + BLIND_CANDS; // 122,182
const BLIND_REJ_AT: usize = BLIND_FIN_AT + BLIND_CANDS; // 122,310
const BLIND_GAP_AT: usize = BLIND_REJ_AT + BLIND_CANDS; // 122,438 (128 * 8)
const BLIND_POS_HI_AT: usize = BLIND_GAP_AT + 8 * BLIND_CANDS; // 123,462 (49 * 16)
const BLIND_POS_LO_AT: usize = BLIND_POS_HI_AT + 16 * TAU; // 124,246 (49 * 8)
const BLIND_J_HI_AT: usize = BLIND_POS_LO_AT + 8 * TAU; // 124,638 (49 * 16)
const BLIND_J_LO_AT: usize = BLIND_J_HI_AT + 16 * TAU; // 125,422 (49 * 16)
const BLIND_RD_STEP_AT: usize = BLIND_J_LO_AT + 16 * TAU; // 126,206 (1,176)
const BLIND_RD_SLOT_AT: usize = BLIND_RD_STEP_AT + BLIND_TRI; // 127,382 (1,176)
const BLIND_MOVED_AT: usize = BLIND_RD_SLOT_AT + BLIND_TRI; // 128,558 (49)
const BLIND_MOVED_NEG_AT: usize = BLIND_MOVED_AT + TAU; // 128,607 (49)
const BLIND_STEP_READ_AT: usize = BLIND_MOVED_NEG_AT + TAU; // 128,656 (49)
const BLIND_SLOT_READ_AT: usize = BLIND_STEP_READ_AT + TAU; // 128,705 (49)
const BLIND_STEP_NEG_AT: usize = BLIND_SLOT_READ_AT + TAU; // 128,754 (49)
const BLIND_SLOT_NEG_AT: usize = BLIND_STEP_NEG_AT + TAU; // 128,803 (49)
const BLIND_NZ_AT: usize = BLIND_SLOT_NEG_AT + TAU; // 128,852 (256)
const BLIND_NEG_AT: usize = BLIND_NZ_AT + N; // 129,108 (256)
const BLIND_PAD_AT: usize = BLIND_NEG_AT + N; // 129,364
const BLIND_PAD_BITS: usize = (1 << RECORD_VARS) - BLIND_PAD_AT; // 1,708
const BLIND_SPAN: usize = BLIND_PAD_AT - BLIND_SIB_STREAM_AT; // 8,910

/// Public constant Hamming weight enforced on the `2^17`-bit main table of [`DovetailBlindLinked`].
/// Base weight centers near `59,578` (`σ ≈ 173`); `1,708` padding bits cover `[58,724 .. 60,432]`
/// (`±4.95σ`), removing the Hamming-weight side channel from `OuterLab71Proof.weight`.
pub const BLIND_CONSTANT_WEIGHT: u128 = 60_432;

const Q_VARS: usize = 12;
const Q_BITS: usize = 36;
const Q_CELLS: usize = REPS * Q_BITS; // 216
/// Public constant Hamming weight enforced on the `2^12`-bit quotient table (`216` data + `3,880` pad).
pub const BLIND_Q_CONSTANT_WEIGHT: u128 = 2_048;

const _: () = assert!(BLIND_PAD_AT < (1 << RECORD_VARS));
const _: () = assert!(BLIND_PAD_BITS == 1708);
const _: () = assert!(Q_CELLS < (1 << Q_VARS));
const _: () = assert!(BLIND_Q_CONSTANT_WEIGHT as usize >= Q_CELLS && (BLIND_Q_CONSTANT_WEIGHT as usize) <= (1 << Q_VARS) - Q_CELLS);

/// Number of blind linear identities (excluding the 6 module equations in `IDENTITIES`).
const BLIND_LIN_COUNT: usize = 2 + 2 * BLIND_CANDS + 7 * TAU; // 601
/// Total identities batched with powers of `α` on `root_main`: `IDENTITIES + 601 + 4 gate evals`.
const BLIND_TOTAL_IDENTITIES: usize = IDENTITIES + BLIND_LIN_COUNT + 4; // 6,756

const GATE_VARS: usize = 14;
const GATE_LEN: usize = 1 << GATE_VARS; // 16,384
const GATE_FIN_AT: usize = 0; // 128
const GATE_POS_AT: usize = GATE_FIN_AT + BLIND_CANDS; // 128 (49 * 128 = 6,272)
const GATE_RD_STEP_AT: usize = GATE_POS_AT + TAU * BLIND_CANDS; // 6,400 (1,176)
const GATE_RD_SLOT_AT: usize = GATE_RD_STEP_AT + BLIND_TRI; // 7,576 (1,176)
const GATE_MOVED_NEG_AT: usize = GATE_RD_SLOT_AT + BLIND_TRI; // 8,752 (49)
const GATE_STEP_NEG_AT: usize = GATE_MOVED_NEG_AT + TAU; // 8,801 (49)
const GATE_SLOT_NEG_AT: usize = GATE_STEP_NEG_AT + TAU; // 8,850 (49)
const GATE_NZ_AT: usize = GATE_SLOT_NEG_AT + TAU; // 8,899 (49)
const GATE_NEG_AT: usize = GATE_NZ_AT + TAU; // 8,948 (49)
const GATE_COUNT: usize = GATE_NEG_AT + TAU; // 8,997
const _: () = assert!(GATE_COUNT <= GATE_LEN);

#[inline]
const fn tri_idx(lo: usize, hi: usize) -> usize {
    hi * (hi - 1) / 2 + lo
}

/// Cached `OuterLab71Params` for the `2^12`-bit quotient table (`q_root`) at `tier`.
pub fn blind_q_params(tier: SecurityTier) -> &'static OuterLab71Params {
    static EVERYDAY80: OnceLock<OuterLab71Params> = OnceLock::new();
    static STANDARD128: OnceLock<OuterLab71Params> = OnceLock::new();
    let slot = match tier {
        SecurityTier::Everyday80 => &EVERYDAY80,
        SecurityTier::Standard128 => &STANDARD128,
    };
    slot.get_or_init(|| {
        let mut seed = [0u8; 32];
        shake256_parts(
            &[b"dsig-realcrypto/mldsa65-dovetail-blind/q-crs/v1", &[tier as u8]],
            &mut seed,
        );
        OuterLab71Params::setup_norm1_for_tier(Q_VARS, tier, seed).expect("2^12 OuterLab71 setup succeeds")
    })
}

fn blind_linked_digest32_layout(ctx_len: usize) -> RecordLayout {
    debug_assert!(ctx_len <= MAX_DOVETAIL_CTX_LEN);
    let e_bit_start = 8 * (64 + 2 + ctx_len);
    let e_bit_end = e_bit_start + 256;
    let mut perms = Vec::with_capacity(2 + CHAIN);

    // Permutation 0: `mu = SHAKE256(tr (64 B) || [0, |ctx|] || ctx || e (32 B), 64)`.
    let p0_in: Vec<Vec<u32>> = (0..STATE_BITS)
        .map(|j| {
            if (e_bit_start..e_bit_end).contains(&j) {
                let rel = j - e_bit_start;
                let (byte_t, bit_b) = (rel / 8, rel % 8);
                vec![(LINK_E_AT + 8 * (31 - byte_t) + bit_b) as u32]
            } else {
                Vec::new()
            }
        })
        .collect();
    let p0_out: Vec<Option<u32>> = (0..STATE_BITS)
        .map(|j| {
            if j < MU_BITS {
                Some((LINK_MU_AT + j) as u32)
            } else {
                Some((LINK_PERM0_TAIL_AT + j - MU_BITS) as u32)
            }
        })
        .collect();
    perms.push(PermSlots { out_cells: p0_out, in_cells: p0_in });

    // Permutations 1..=7: `c_tilde = SHAKE256(mu || w1Encode(w1), 48)` with `c_tilde` committed in `BLIND_CTILDE_AT`.
    for k in 0..CHAIN {
        let in_cells = (0..STATE_BITS)
            .map(|j| {
                let mut v = Vec::new();
                if k > 0 {
                    v.push((1600 * (k - 1) + j) as u32);
                }
                if j < RATE_BITS {
                    let m = RATE_BITS * k + j;
                    if m < MU_BITS {
                        v.push((LINK_MU_AT + m) as u32);
                    } else if (MU_BITS..MU_BITS + W1_BITS).contains(&m) {
                        v.push((W1_AT + m - MU_BITS) as u32);
                    }
                }
                v
            })
            .collect();
        if k + 1 < CHAIN {
            perms.push(PermSlots::stored((1600 * k) as u32, in_cells));
        } else {
            let out_cells = (0..STATE_BITS)
                .map(|j| {
                    if j < CT_BITS {
                        Some((BLIND_CTILDE_AT + j) as u32)
                    } else {
                        Some((OUT_LAST + j - CT_BITS) as u32)
                    }
                })
                .collect();
            perms.push(PermSlots { out_cells, in_cells });
        }
    }

    // Permutation 8: `s = SHAKE256(c_tilde, 136)` (first rate block for `SampleInBall`).
    let p8_in: Vec<Vec<u32>> = (0..STATE_BITS)
        .map(|j| if j < CT_BITS { vec![(BLIND_CTILDE_AT + j) as u32] } else { Vec::new() })
        .collect();
    let p8_out: Vec<Option<u32>> = (0..STATE_BITS)
        .map(|j| {
            if j < BLIND_SIB_RATE_BITS {
                Some((BLIND_SIB_STREAM_AT + j) as u32)
            } else {
                Some((BLIND_SIB_TAIL_AT + j - BLIND_SIB_RATE_BITS) as u32)
            }
        })
        .collect();
    perms.push(PermSlots { out_cells: p8_out, in_cells: p8_in });

    RecordLayout { record_vars: RECORD_VARS, perms }
}

fn blind_linked_public_states(key: &KeyData, ctx: &[u8]) -> ([State; 2 + CHAIN], [State; 2 + CHAIN]) {
    let mut blk0 = [0u8; 136];
    blk0[..64].copy_from_slice(&key.tr);
    blk0[64] = 0;
    blk0[65] = ctx.len() as u8;
    blk0[66..66 + ctx.len()].copy_from_slice(ctx);
    let pad_at = 66 + ctx.len() + 32;
    blk0[pad_at] ^= 0x1F;
    blk0[135] ^= 0x80;

    let mut blk8 = [0u8; 136];
    blk8[CTILDE_BYTES] ^= 0x1F;
    blk8[135] ^= 0x80;

    let mut publics = [[0u64; 25]; 2 + CHAIN];
    publics[0] = block_state(&blk0);
    let pad_tail = padded_message(&[0u8; 64], &[0u8; W1_BYTES]);
    publics[CHAIN] = block_state(&pad_tail[136 * (CHAIN - 1)..136 * CHAIN]);
    publics[CHAIN + 1] = block_state(&blk8);

    let public_outs = [[0u64; 25]; 2 + CHAIN];
    (publics, public_outs)
}

fn blind_statement_digest(
    tier: SecurityTier,
    key: &KeyData,
    ctx: &[u8],
    prefix_pair: &([u8; 32], [u8; 32]),
) -> [u8; 32] {
    let ctx_len = [ctx.len() as u8];
    let tier_tag = [tier as u8];
    let mut digest = [0u8; 32];
    shake256_parts(
        &[
            DOVETAIL_BLIND_PROTOCOL,
            &tier_tag,
            &key.tr,
            &ctx_len,
            ctx,
            &prefix_pair.0,
            &prefix_pair.1,
        ],
        &mut digest,
    );
    digest
}

/// Populate `BLIND_CTILDE_AT .. BLIND_PAD_AT` for `c_tilde`, returning `None` if `SampleInBall`
/// needs more than the first rate block (`128` candidates; probability `< 2^-100`).
fn fill_blind_challenge_cells(bits: &mut [u64], c_tilde: &[u8; CTILDE_BYTES]) -> Option<[i32; N]> {
    // Store `c_tilde` bits (384 bits, little-endian bit order matching `block_state`).
    for (byte_i, &b) in c_tilde.iter().enumerate() {
        for bit in 0..8 {
            set_bit(bits, BLIND_CTILDE_AT + 8 * byte_i + bit, (b >> bit) & 1 == 1);
        }
    }
    // Squeeze first rate block of `SHAKE256(c_tilde, 136)`.
    let mut blk8 = [0u8; 136];
    blk8[..CTILDE_BYTES].copy_from_slice(c_tilde);
    blk8[CTILDE_BYTES] ^= 0x1F;
    blk8[135] ^= 0x80;
    let mut st8 = block_state(&blk8);
    keccak_f(&mut st8);
    for j in 0..STATE_BITS {
        let v = (st8[j / 64] >> (j % 64)) & 1 == 1;
        if j < BLIND_SIB_RATE_BITS {
            set_bit(bits, BLIND_SIB_STREAM_AT + j, v);
        } else {
            set_bit(bits, BLIND_SIB_TAIL_AT + j - BLIND_SIB_RATE_BITS, v);
        }
    }
    let mut stream = [0u8; 136];
    for i in 0..136 {
        stream[i] = ((st8[i / 8] >> (8 * (i % 8))) & 0xFF) as u8;
    }
    let signs = u64::from_le_bytes(stream[..8].try_into().unwrap());
    let sgn = |k: usize| ((signs >> k) & 1) as u8;

    #[derive(Clone, Copy)]
    enum Src {
        Zero,
        Step(usize),
        Slot(usize),
    }

    let mut src = [Src::Zero; N];
    let mut c = [0i32; N];
    let mut moved = [0u8; TAU];
    let mut moved_neg = [0u8; TAU];
    let mut step_read = [0u8; TAU];
    let mut slot_read = [0u8; TAU];
    let mut count = 0usize;

    for m in 0..BLIND_CANDS {
        let cand = stream[8 + m] as usize;
        if count < TAU {
            if cand <= 207 + count {
                let k = count;
                set_bit(bits, BLIND_ACC_AT + m, true);
                if k == TAU - 1 {
                    set_bit(bits, BLIND_FIN_AT + m, true);
                }
                let gap = (cand + 48 - count) as u64;
                debug_assert!(gap < 256);
                put_word(bits, BLIND_GAP_AT + 8 * m, gap, 8);
                set_bit(bits, BLIND_POS_HI_AT + 16 * k + (m / 8), true);
                set_bit(bits, BLIND_POS_LO_AT + 8 * k + (m % 8), true);
                set_bit(bits, BLIND_J_HI_AT + 16 * k + (cand / 16), true);
                set_bit(bits, BLIND_J_LO_AT + 16 * k + (cand % 16), true);

                match src[cand] {
                    Src::Zero => {
                        moved[k] = 0;
                        moved_neg[k] = 0;
                    }
                    Src::Step(kp) => {
                        set_bit(bits, BLIND_RD_STEP_AT + tri_idx(kp, k), true);
                        step_read[kp] = 1;
                        moved[k] = 1;
                        moved_neg[k] = sgn(kp);
                    }
                    Src::Slot(l) => {
                        set_bit(bits, BLIND_RD_SLOT_AT + tri_idx(l, k), true);
                        slot_read[l] = 1;
                        moved[k] = 1;
                        moved_neg[k] = moved_neg[l];
                    }
                }
                set_bit(bits, BLIND_MOVED_AT + k, moved[k] == 1);
                set_bit(bits, BLIND_MOVED_NEG_AT + k, moved_neg[k] == 1);

                c[207 + k] = c[cand];
                c[cand] = if sgn(k) == 1 { -1 } else { 1 };
                if cand != 207 + k && moved[k] == 1 {
                    src[207 + k] = Src::Slot(k);
                }
                src[cand] = Src::Step(k);
                count += 1;
            } else {
                set_bit(bits, BLIND_REJ_AT + m, true);
                let gap = (cand - count - 208) as u64;
                debug_assert!(gap < 256);
                put_word(bits, BLIND_GAP_AT + 8 * m, gap, 8);
            }
        } else {
            put_word(bits, BLIND_GAP_AT + 8 * m, cand as u64, 8);
        }
    }
    if count != TAU {
        return None;
    }

    for k in 0..TAU {
        set_bit(bits, BLIND_STEP_READ_AT + k, step_read[k] == 1);
        set_bit(bits, BLIND_SLOT_READ_AT + k, slot_read[k] == 1);
        let sn = (1 - step_read[k]) * sgn(k);
        let sln = (1 - slot_read[k]) * moved_neg[k];
        set_bit(bits, BLIND_STEP_NEG_AT + k, sn == 1);
        set_bit(bits, BLIND_SLOT_NEG_AT + k, sln == 1);
    }
    for x in 0..N {
        set_bit(bits, BLIND_NZ_AT + x, c[x] != 0);
        set_bit(bits, BLIND_NEG_AT + x, c[x] == -1);
    }
    Some(c)
}

/// Pad a packed bit table starting at `pad_at` (`pad_bits` cells) to exact Hamming weight `target`,
/// using a Fisher-Yates selection seeded from `seed` so padding positions vary freshly across shows.
fn pad_to_constant_weight(
    bits: &mut [u64],
    pad_at: usize,
    pad_bits: usize,
    target: usize,
    seed: &[u8; 32],
) -> bool {
    let base: usize = bits.iter().map(|w| w.count_ones() as usize).sum();
    if base > target || target - base > pad_bits {
        return false;
    }
    let need = target - base;
    let mut idxs: Vec<usize> = (0..pad_bits).collect();
    let mut rng_buf = vec![0u8; 4 * need.max(1)];
    shake256_parts(&[b"dsig-realcrypto/mldsa65-dovetail-blind/pad/v1", seed], &mut rng_buf);
    for i in 0..need {
        let r = u32::from_le_bytes(rng_buf[4 * i..4 * i + 4].try_into().unwrap()) as usize;
        let j = i + (r % (pad_bits - i));
        idxs.swap(i, j);
        set_bit(bits, pad_at + idxs[i], true);
    }
    debug_assert_eq!(bits.iter().map(|w| w.count_ones() as usize).sum::<usize>(), target);
    true
}

/// Degree-4 univariate sum-check proof over `GATE_VARS = 14` variables for
/// `Σ_{g < 2^14} M(g) * (A(g) * B(g) * C(g) - D(g)) = 0`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlindGateSumcheckProof {
    /// Per round: `[s(0), s(2), s(3), s(4)]` (`s(1) = claim - s(0)`).
    pub rounds: [[Ext5; 4]; GATE_VARS],
    /// Final MLE evaluations `[A(r_sc), B(r_sc), C(r_sc), D(r_sc)]`.
    pub evals: [Ext5; 4],
}

impl BlindGateSumcheckProof {
    pub const WIRE_BYTES: usize = (GATE_VARS * 4 + 4) * EXT_BYTES;

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(Self::WIRE_BYTES);
        for r in &self.rounds {
            for e in r {
                out.extend_from_slice(&e.to_bytes());
            }
        }
        for e in &self.evals {
            out.extend_from_slice(&e.to_bytes());
        }
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != Self::WIRE_BYTES {
            return None;
        }
        let mut it = bytes.chunks_exact(EXT_BYTES);
        let mut rounds = [[Ext5::ZERO; 4]; GATE_VARS];
        for r in &mut rounds {
            for e in r.iter_mut() {
                *e = Ext5::from_canonical_bytes(it.next()?)?;
            }
        }
        let mut evals = [Ext5::ZERO; 4];
        for e in &mut evals {
            *e = Ext5::from_canonical_bytes(it.next()?)?;
        }
        Some(Self { rounds, evals })
    }
}

/// Evaluate a degree-4 univariate polynomial given `[s(0), s(1), s(2), s(3), s(4)]` at `r ∈ Ext5`.
fn eval_deg4(s: [Ext5; 5], r: Ext5) -> Ext5 {
    // Inverses in `F_p` (`p = 2^61 - 2^54 + 1`) of the Lagrange denominators `[24, -6, 4, -6, 24]`.
    const INV4: Fp = Fp::new(4).inverse();
    const INV6: Fp = Fp::new(6).inverse();
    const INV24: Fp = Fp::new(24).inverse();
    let inv_denoms = [INV24, -INV6, INV4, -INV6, INV24];

    let pts = [
        Ext5::ZERO,
        Ext5::ONE,
        Ext5::from_base(Fp::new(2)),
        Ext5::from_base(Fp::new(3)),
        Ext5::from_base(Fp::new(4)),
    ];
    let mut out = Ext5::ZERO;
    for k in 0..5 {
        let mut num = Ext5::ONE;
        for m in 0..5 {
            if m != k {
                num *= r - pts[m];
            }
        }
        out += s[k] * num.mul_base(inv_denoms[k]);
    }
    out
}

fn blind_gate_weights_table(
    rho_gate: &[Ext5; GATE_VARS],
    gamma_nz: Ext5,
    gamma_neg: Ext5,
) -> Vec<Ext5> {
    let mut m = eq_table(rho_gate);
    for g in GATE_NZ_AT..GATE_NEG_AT {
        m[g] = gamma_nz;
    }
    for g in GATE_NEG_AT..GATE_COUNT {
        m[g] = gamma_neg;
    }
    for g in GATE_COUNT..GATE_LEN {
        m[g] = Ext5::ZERO;
    }
    m
}

fn read_u8_bits(bits: &[u64], at: usize) -> i64 {
    let mut v = 0i64;
    for b in 0..8 {
        if bit_at(bits, at + b) {
            v |= 1 << b;
        }
    }
    v
}

/// Evaluate `(A, B, C, D)` at all `GATE_LEN = 2^14` gates directly from the committed `bits`.
fn eval_blind_gates(
    bits: &[u64],
    e_lo: &[Ext5],
    e_hi: &[Ext5],
) -> (Vec<Ext5>, Vec<Ext5>, Vec<Ext5>, Vec<Ext5>) {
    let bit_f = |at: usize| -> i64 { bit_at(bits, at) as i64 };
    let bit_e = |at: usize| -> Ext5 { if bit_at(bits, at) { Ext5::ONE } else { Ext5::ZERO } };
    let mut acc = [0i64; BLIND_CANDS];
    let mut count = [0i64; BLIND_CANDS];
    let mut cands = [0i64; BLIND_CANDS];
    let mut running = 0i64;
    for m in 0..BLIND_CANDS {
        count[m] = running;
        acc[m] = bit_f(BLIND_ACC_AT + m);
        running += acc[m];
        cands[m] = read_u8_bits(bits, BLIND_SIB_STREAM_AT + 64 + 8 * m);
    }
    let mut jv = [0i64; TAU];
    let mut sgn = [0i64; TAU];
    let mut moved = [0i64; TAU];
    let mut moved_neg = [0i64; TAU];
    let mut step_read = [0i64; TAU];
    let mut slot_read = [0i64; TAU];
    let mut step_neg = [0i64; TAU];
    let mut slot_neg = [0i64; TAU];
    let mut jhi_eval = [Ext5::ZERO; TAU];
    let mut jlo_eval = [Ext5::ZERO; TAU];
    for k in 0..TAU {
        let mut j = 0i64;
        for a in 0..16 {
            if bit_at(bits, BLIND_J_HI_AT + 16 * k + a) {
                j += (16 * a) as i64;
                jhi_eval[k] += e_hi[a];
            }
        }
        for b in 0..16 {
            if bit_at(bits, BLIND_J_LO_AT + 16 * k + b) {
                j += b as i64;
                jlo_eval[k] += e_lo[b];
            }
        }
        jv[k] = j;
        sgn[k] = bit_f(BLIND_SIB_STREAM_AT + k);
        moved[k] = bit_f(BLIND_MOVED_AT + k);
        moved_neg[k] = bit_f(BLIND_MOVED_NEG_AT + k);
        step_read[k] = bit_f(BLIND_STEP_READ_AT + k);
        slot_read[k] = bit_f(BLIND_SLOT_READ_AT + k);
        step_neg[k] = bit_f(BLIND_STEP_NEG_AT + k);
        slot_neg[k] = bit_f(BLIND_SLOT_NEG_AT + k);
    }

    let mut a_arr = vec![Ext5::ZERO; GATE_LEN];
    let mut b_arr = vec![Ext5::ZERO; GATE_LEN];
    let mut c_arr = vec![Ext5::ZERO; GATE_LEN];
    let mut d_arr = vec![Ext5::ZERO; GATE_LEN];

    // 1. fin_gate
    for m in 0..BLIND_CANDS {
        let g = GATE_FIN_AT + m;
        a_arr[g] = bit_e(BLIND_FIN_AT + m);
        b_arr[g] = Ext5::from_base(fp_i(1 - acc[m] as i128));
        c_arr[g] = Ext5::ONE;
    }
    // 2. pos_gate
    for k in 0..TAU {
        for u in 0..16 {
            let ph = bit_e(BLIND_POS_HI_AT + 16 * k + u);
            for v in 0..8 {
                let m = 8 * u + v;
                let g = GATE_POS_AT + BLIND_CANDS * k + m;
                a_arr[g] = ph;
                b_arr[g] = bit_e(BLIND_POS_LO_AT + 8 * k + v);
                let expr = (jv[k] - cands[m]) + 256 * (1 - acc[m]) + 512 * (count[m] - k as i64);
                c_arr[g] = Ext5::from_base(fp_i(expr as i128));
            }
        }
    }
    // 3. rdStep_gate
    for k in 1..TAU {
        for kp in 0..k {
            let idx = tri_idx(kp, k);
            let g = GATE_RD_STEP_AT + idx;
            a_arr[g] = bit_e(BLIND_RD_STEP_AT + idx);
            let expr = (jv[k] - jv[kp]) + 256 * (moved_neg[k] - sgn[kp]);
            b_arr[g] = Ext5::from_base(fp_i(expr as i128));
            c_arr[g] = Ext5::ONE;
        }
    }
    // 4. rdSlot_gate
    for k in 1..TAU {
        for l in 0..k {
            let idx = tri_idx(l, k);
            let g = GATE_RD_SLOT_AT + idx;
            a_arr[g] = bit_e(BLIND_RD_SLOT_AT + idx);
            let expr = (jv[k] - 207 - l as i64) + 512 * (moved_neg[k] - moved_neg[l]) + 2048 * (1 - moved[l]);
            b_arr[g] = Ext5::from_base(fp_i(expr as i128));
            c_arr[g] = Ext5::ONE;
        }
    }
    // 5. movedNeg_gate
    for k in 0..TAU {
        let g = GATE_MOVED_NEG_AT + k;
        a_arr[g] = Ext5::from_base(fp_i(moved_neg[k] as i128));
        b_arr[g] = Ext5::from_base(fp_i(1 - moved[k] as i128));
        c_arr[g] = Ext5::ONE;
    }
    // 6. stepNeg_gate
    for k in 0..TAU {
        let g = GATE_STEP_NEG_AT + k;
        a_arr[g] = Ext5::from_base(fp_i(1 - step_read[k] as i128));
        b_arr[g] = Ext5::from_base(fp_i(sgn[k] as i128));
        c_arr[g] = Ext5::ONE;
        d_arr[g] = Ext5::from_base(fp_i(step_neg[k] as i128));
    }
    // 7. slotNeg_gate
    for l in 0..TAU {
        let g = GATE_SLOT_NEG_AT + l;
        a_arr[g] = Ext5::from_base(fp_i(1 - slot_read[l] as i128));
        b_arr[g] = Ext5::from_base(fp_i(moved_neg[l] as i128));
        c_arr[g] = Ext5::ONE;
        d_arr[g] = Ext5::from_base(fp_i(slot_neg[l] as i128));
    }
    // 8 & 9. nz_def & neg_def
    let mut nz_lin = Ext5::ZERO;
    let mut neg_lin = Ext5::ZERO;
    for x in 0..N {
        let ex = e_hi[x / 16] * e_lo[x % 16];
        if bit_at(bits, BLIND_NZ_AT + x) {
            nz_lin += ex;
        }
        if bit_at(bits, BLIND_NEG_AT + x) {
            neg_lin += ex;
        }
    }
    for l in 0..TAU {
        let x = 207 + l;
        let ex = e_hi[x / 16] * e_lo[x % 16];
        nz_lin -= scale(ex, (moved[l] - slot_read[l]) as i128);
        neg_lin -= scale(ex, slot_neg[l] as i128);
    }
    for k in 0..TAU {
        let gn = GATE_NZ_AT + k;
        a_arr[gn] = Ext5::from_base(fp_i(1 - step_read[k] as i128));
        b_arr[gn] = jhi_eval[k];
        c_arr[gn] = jlo_eval[k];
        if k == 0 {
            d_arr[gn] = nz_lin;
        }
        let gng = GATE_NEG_AT + k;
        a_arr[gng] = Ext5::from_base(fp_i(step_neg[k] as i128));
        b_arr[gng] = jhi_eval[k];
        c_arr[gng] = jlo_eval[k];
        if k == 0 {
            d_arr[gng] = neg_lin;
        }
    }
    (a_arr, b_arr, c_arr, d_arr)
}

fn prove_blind_gate_sumcheck(
    mut m_arr: Vec<Ext5>,
    mut a_arr: Vec<Ext5>,
    mut b_arr: Vec<Ext5>,
    mut c_arr: Vec<Ext5>,
    mut d_arr: Vec<Ext5>,
    t: &mut BinTranscript,
) -> (BlindGateSumcheckProof, [Ext5; GATE_VARS]) {
    let mut rounds = [[Ext5::ZERO; 4]; GATE_VARS];
    let mut r_sc = [Ext5::ZERO; GATE_VARS];
    let mut len = GATE_LEN;
    for round in 0..GATE_VARS {
        let half = len / 2;
        let mut s = [Ext5::ZERO; 4]; // t = 0, 2, 3, 4
        for j in 0..half {
            let (m0, m1) = (m_arr[2 * j], m_arr[2 * j + 1]);
            let (a0, a1) = (a_arr[2 * j], a_arr[2 * j + 1]);
            let (b0, b1) = (b_arr[2 * j], b_arr[2 * j + 1]);
            let (c0, c1) = (c_arr[2 * j], c_arr[2 * j + 1]);
            let (d0, d1) = (d_arr[2 * j], d_arr[2 * j + 1]);
            let (dm, da, db, dc, dd) = (m1 - m0, a1 - a0, b1 - b0, c1 - c0, d1 - d0);
            s[0] += m0 * (a0 * b0 * c0 - d0);
            let (mut mv, mut av, mut bv, mut cv, mut dv) = (m1 + dm, a1 + da, b1 + db, c1 + dc, d1 + dd);
            s[1] += mv * (av * bv * cv - dv);
            mv += dm;
            av += da;
            bv += db;
            cv += dc;
            dv += dd;
            s[2] += mv * (av * bv * cv - dv);
            mv += dm;
            av += da;
            bv += db;
            cv += dc;
            dv += dd;
            s[3] += mv * (av * bv * cv - dv);
        }
        rounds[round] = s;
        t.absorb_field(b"mldsa65-dovetail-blind/gate-sc-round", &s);
        let r = WordChannel::challenge::<Ext5>(t);
        r_sc[round] = r;
        for j in 0..half {
            m_arr[j] = m_arr[2 * j] + r * (m_arr[2 * j + 1] - m_arr[2 * j]);
            a_arr[j] = a_arr[2 * j] + r * (a_arr[2 * j + 1] - a_arr[2 * j]);
            b_arr[j] = b_arr[2 * j] + r * (b_arr[2 * j + 1] - b_arr[2 * j]);
            c_arr[j] = c_arr[2 * j] + r * (c_arr[2 * j + 1] - c_arr[2 * j]);
            d_arr[j] = d_arr[2 * j] + r * (d_arr[2 * j + 1] - d_arr[2 * j]);
        }
        len = half;
    }
    let evals = [a_arr[0], b_arr[0], c_arr[0], d_arr[0]];
    t.absorb_field(b"mldsa65-dovetail-blind/gate-sc-evals", &evals);
    (BlindGateSumcheckProof { rounds, evals }, r_sc)
}

fn verify_blind_gate_sumcheck(
    m_arr: &[Ext5],
    proof: &BlindGateSumcheckProof,
    t: &mut BinTranscript,
) -> Option<[Ext5; GATE_VARS]> {
    let mut claim = Ext5::ZERO;
    let mut r_sc = [Ext5::ZERO; GATE_VARS];
    for round in 0..GATE_VARS {
        let s = proof.rounds[round];
        let s1 = claim - s[0];
        t.absorb_field(b"mldsa65-dovetail-blind/gate-sc-round", &s);
        let r = WordChannel::challenge::<Ext5>(t);
        r_sc[round] = r;
        claim = eval_deg4([s[0], s1, s[1], s[2], s[3]], r);
    }
    t.absorb_field(b"mldsa65-dovetail-blind/gate-sc-evals", &proof.evals);
    let m_eval = dsig_field::poly::mle_eval(m_arr, &r_sc);
    let [va, vb, vc, vd] = proof.evals;
    if m_eval * (va * vb * vc - vd) != claim {
        return None;
    }
    Some(r_sc)
}

/// Build the combined weights over `[BLIND_SIB_STREAM_AT .. BLIND_PAD_AT]` (`BLIND_SPAN` cells)
/// and the scalar RHS contribution for:
/// - the challenge term `Σ V[rep][i] (nz[i] - 2 neg[i])` of the 6 module equations,
/// - all 601 blind linear identities (`Cells.Ok`),
/// - the 4 final gate sum-check evaluations `[A(r_sc), B(r_sc), C(r_sc), D(r_sc)]`.
#[allow(clippy::too_many_arguments)]
fn build_blind_weights_and_rhs(
    pw_a: &[Ext5],
    key: &KeyCong,
    e_lo: &[Ext5],
    e_hi: &[Ext5],
    eq_sc: &[Ext5],
    gate_evals: &[Ext5; 4],
) -> (Vec<Ext5>, Ext5) {
    let mut bw = vec![Ext5::ZERO; BLIND_SPAN];
    let mut rhs = Ext5::ZERO;
    let add_cell = |bw: &mut [Ext5], abs_cell: usize, w: Ext5| {
        bw[abs_cell - BLIND_SIB_STREAM_AT] += w;
    };
    let add_j = |bw: &mut [Ext5], k: usize, w: Ext5| {
        for a in 0..16 {
            bw[BLIND_J_HI_AT + 16 * k + a - BLIND_SIB_STREAM_AT] += scale(w, (16 * a) as i128);
        }
        for b in 0..16 {
            bw[BLIND_J_LO_AT + 16 * k + b - BLIND_SIB_STREAM_AT] += scale(w, b as i128);
        }
    };
    let add_u8 = |bw: &mut [Ext5], abs_at: usize, w: Ext5| {
        for bit in 0..8 {
            bw[abs_at + bit - BLIND_SIB_STREAM_AT] += scale(w, 1i128 << bit);
        }
    };

    // 1. Challenge terms in the 6 module equations (`M_HINT + 1 + rep`).
    for rep in 0..REPS {
        let ar = pw_a[M_HINT + 1 + rep];
        for i in 0..N {
            let v = key.vt[rep][i] as i128;
            add_cell(&mut bw, BLIND_NZ_AT + i, scale(ar, v));
            add_cell(&mut bw, BLIND_NEG_AT + i, scale(ar, -2 * v));
        }
    }

    // 2. All 601 blind linear identities (`IDENTITIES .. IDENTITIES + BLIND_LIN_COUNT`).
    let lin = &pw_a[IDENTITIES..IDENTITIES + BLIND_LIN_COUNT];
    // 2a. fin_one: Σ fin[m] = 1
    let a_fin = lin[0];
    for m in 0..BLIND_CANDS {
        add_cell(&mut bw, BLIND_FIN_AT + m, a_fin);
    }
    rhs += a_fin;
    // 2b. acc_total: Σ acc[m] = 49
    let a_acc = lin[1];
    for m in 0..BLIND_CANDS {
        add_cell(&mut bw, BLIND_ACC_AT + m, a_acc);
    }
    rhs += scale(a_acc, TAU as i128);
    // 2c. rej_def (2..130): rej[m] + acc[m] + Σ_{i<m} fin[i] = 1
    let a_rej = &lin[2..2 + BLIND_CANDS];
    let mut suf_rej = Ext5::ZERO;
    for i in (0..BLIND_CANDS).rev() {
        add_cell(&mut bw, BLIND_FIN_AT + i, suf_rej);
        suf_rej += a_rej[i];
        add_cell(&mut bw, BLIND_REJ_AT + i, a_rej[i]);
        add_cell(&mut bw, BLIND_ACC_AT + i, a_rej[i]);
        rhs += a_rej[i];
    }
    // 2d. gap_def (130..258): cand(m) - Σ_{i<m} acc[i] + Σ_{i<m} fin[i] - 256 rej[m] - gap[m] = -48
    let a_gap = &lin[2 + BLIND_CANDS..2 + 2 * BLIND_CANDS];
    let mut suf_gap = Ext5::ZERO;
    for i in (0..BLIND_CANDS).rev() {
        add_cell(&mut bw, BLIND_ACC_AT + i, -suf_gap);
        add_cell(&mut bw, BLIND_FIN_AT + i, suf_gap);
        suf_gap += a_gap[i];
        add_u8(&mut bw, BLIND_SIB_STREAM_AT + 64 + 8 * i, a_gap[i]);
        add_cell(&mut bw, BLIND_REJ_AT + i, scale(a_gap[i], -256));
        add_u8(&mut bw, BLIND_GAP_AT + 8 * i, -a_gap[i]);
        rhs += scale(a_gap[i], -48);
    }
    // 2e. posHi_one, posLo_one, jHi_one, jLo_one
    let mut off = 2 + 2 * BLIND_CANDS;
    for k in 0..TAU {
        let w = lin[off + k];
        for u in 0..16 {
            add_cell(&mut bw, BLIND_POS_HI_AT + 16 * k + u, w);
        }
        rhs += w;
    }
    off += TAU;
    for k in 0..TAU {
        let w = lin[off + k];
        for v in 0..8 {
            add_cell(&mut bw, BLIND_POS_LO_AT + 8 * k + v, w);
        }
        rhs += w;
    }
    off += TAU;
    for k in 0..TAU {
        let w = lin[off + k];
        for a in 0..16 {
            add_cell(&mut bw, BLIND_J_HI_AT + 16 * k + a, w);
        }
        rhs += w;
    }
    off += TAU;
    for k in 0..TAU {
        let w = lin[off + k];
        for b in 0..16 {
            add_cell(&mut bw, BLIND_J_LO_AT + 16 * k + b, w);
        }
        rhs += w;
    }
    off += TAU;
    // 2f. moved_def: moved[k] - Σ_{k'<k} rdStep[k'][k] - Σ_{l<k} rdSlot[l][k] = 0
    for k in 0..TAU {
        let w = lin[off + k];
        add_cell(&mut bw, BLIND_MOVED_AT + k, w);
        for prev in 0..k {
            add_cell(&mut bw, BLIND_RD_STEP_AT + tri_idx(prev, k), -w);
            add_cell(&mut bw, BLIND_RD_SLOT_AT + tri_idx(prev, k), -w);
        }
    }
    off += TAU;
    // 2g. stepRead_def: stepRead[k'] - Σ_{k>k'} rdStep[k'][k] = 0
    for kp in 0..TAU {
        let w = lin[off + kp];
        add_cell(&mut bw, BLIND_STEP_READ_AT + kp, w);
        for k in (kp + 1)..TAU {
            add_cell(&mut bw, BLIND_RD_STEP_AT + tri_idx(kp, k), -w);
        }
    }
    off += TAU;
    // 2h. slotRead_def: slotRead[l] - Σ_{k>l} rdSlot[l][k] = 0
    for l in 0..TAU {
        let w = lin[off + l];
        add_cell(&mut bw, BLIND_SLOT_READ_AT + l, w);
        for k in (l + 1)..TAU {
            add_cell(&mut bw, BLIND_RD_SLOT_AT + tri_idx(l, k), -w);
        }
    }
    debug_assert_eq!(off + TAU, BLIND_LIN_COUNT);

    // 3. Fold the 4 gate sum-check evaluations `[A(r_sc), B(r_sc), C(r_sc), D(r_sc)]`.
    let [aa, ab, ac, ad] = [
        pw_a[IDENTITIES + BLIND_LIN_COUNT],
        pw_a[IDENTITIES + BLIND_LIN_COUNT + 1],
        pw_a[IDENTITIES + BLIND_LIN_COUNT + 2],
        pw_a[IDENTITIES + BLIND_LIN_COUNT + 3],
    ];
    let mut const_a = Ext5::ZERO;
    let mut const_b = Ext5::ZERO;
    let mut const_c = Ext5::ZERO;

    // 3.1 fin_gate
    for m in 0..BLIND_CANDS {
        let e = eq_sc[GATE_FIN_AT + m];
        add_cell(&mut bw, BLIND_FIN_AT + m, aa * e);
        const_b += e;
        add_cell(&mut bw, BLIND_ACC_AT + m, -ab * e);
        const_c += e;
    }
    // 3.2 pos_gate
    let mut pos_by_m = [Ext5::ZERO; BLIND_CANDS];
    for k in 0..TAU {
        let mut sum_k = Ext5::ZERO;
        for u in 0..16 {
            let mut sum_u = Ext5::ZERO;
            for v in 0..8 {
                let m = 8 * u + v;
                let e = eq_sc[GATE_POS_AT + BLIND_CANDS * k + m];
                sum_u += e;
                add_cell(&mut bw, BLIND_POS_LO_AT + 8 * k + v, ab * e);
                pos_by_m[m] += e;
            }
            add_cell(&mut bw, BLIND_POS_HI_AT + 16 * k + u, aa * sum_u);
            sum_k += sum_u;
        }
        add_j(&mut bw, k, ac * sum_k);
        const_c += scale(sum_k, 256 - 512 * k as i128);
    }
    let mut suf_pos = Ext5::ZERO;
    for m in (0..BLIND_CANDS).rev() {
        add_cell(&mut bw, BLIND_ACC_AT + m, scale(ac * suf_pos, 512));
        suf_pos += pos_by_m[m];
        add_u8(&mut bw, BLIND_SIB_STREAM_AT + 64 + 8 * m, -(ac * pos_by_m[m]));
        add_cell(&mut bw, BLIND_ACC_AT + m, scale(ac * pos_by_m[m], -256));
    }
    // 3.3 rdStep_gate
    for k in 1..TAU {
        for kp in 0..k {
            let idx = tri_idx(kp, k);
            let e = eq_sc[GATE_RD_STEP_AT + idx];
            add_cell(&mut bw, BLIND_RD_STEP_AT + idx, aa * e);
            add_j(&mut bw, k, ab * e);
            add_j(&mut bw, kp, -(ab * e));
            add_cell(&mut bw, BLIND_MOVED_NEG_AT + k, scale(ab * e, 256));
            add_cell(&mut bw, BLIND_SIB_STREAM_AT + kp, scale(ab * e, -256));
            const_c += e;
        }
    }
    // 3.4 rdSlot_gate
    for k in 1..TAU {
        for l in 0..k {
            let idx = tri_idx(l, k);
            let e = eq_sc[GATE_RD_SLOT_AT + idx];
            add_cell(&mut bw, BLIND_RD_SLOT_AT + idx, aa * e);
            const_b += scale(e, 2048 - 207 - l as i128);
            add_j(&mut bw, k, ab * e);
            add_cell(&mut bw, BLIND_MOVED_NEG_AT + k, scale(ab * e, 512));
            add_cell(&mut bw, BLIND_MOVED_NEG_AT + l, scale(ab * e, -512));
            add_cell(&mut bw, BLIND_MOVED_AT + l, scale(ab * e, -2048));
            const_c += e;
        }
    }
    // 3.5 movedNeg_gate
    for k in 0..TAU {
        let e = eq_sc[GATE_MOVED_NEG_AT + k];
        add_cell(&mut bw, BLIND_MOVED_NEG_AT + k, aa * e);
        const_b += e;
        add_cell(&mut bw, BLIND_MOVED_AT + k, -(ab * e));
        const_c += e;
    }
    // 3.6 stepNeg_gate
    for k in 0..TAU {
        let e = eq_sc[GATE_STEP_NEG_AT + k];
        const_a += e;
        add_cell(&mut bw, BLIND_STEP_READ_AT + k, -(aa * e));
        add_cell(&mut bw, BLIND_SIB_STREAM_AT + k, ab * e);
        const_c += e;
        add_cell(&mut bw, BLIND_STEP_NEG_AT + k, ad * e);
    }
    // 3.7 slotNeg_gate
    for l in 0..TAU {
        let e = eq_sc[GATE_SLOT_NEG_AT + l];
        const_a += e;
        add_cell(&mut bw, BLIND_SLOT_READ_AT + l, -(aa * e));
        add_cell(&mut bw, BLIND_MOVED_NEG_AT + l, ab * e);
        const_c += e;
        add_cell(&mut bw, BLIND_SLOT_NEG_AT + l, ad * e);
    }
    // 3.8 & 3.9 nz_def & neg_def
    for k in 0..TAU {
        let en = eq_sc[GATE_NZ_AT + k];
        const_a += en;
        add_cell(&mut bw, BLIND_STEP_READ_AT + k, -(aa * en));
        let eng = eq_sc[GATE_NEG_AT + k];
        add_cell(&mut bw, BLIND_STEP_NEG_AT + k, aa * eng);
        let eb = en + eng;
        for a in 0..16 {
            add_cell(&mut bw, BLIND_J_HI_AT + 16 * k + a, ab * eb * e_hi[a]);
        }
        for b in 0..16 {
            add_cell(&mut bw, BLIND_J_LO_AT + 16 * k + b, ac * eb * e_lo[b]);
        }
    }
    let en0 = eq_sc[GATE_NZ_AT];
    let eng0 = eq_sc[GATE_NEG_AT];
    for x in 0..N {
        let ex = e_hi[x / 16] * e_lo[x % 16];
        add_cell(&mut bw, BLIND_NZ_AT + x, ad * en0 * ex);
        add_cell(&mut bw, BLIND_NEG_AT + x, ad * eng0 * ex);
    }
    for l in 0..TAU {
        let x = 207 + l;
        let ex = e_hi[x / 16] * e_lo[x % 16];
        add_cell(&mut bw, BLIND_MOVED_AT + l, -(ad * en0 * ex));
        add_cell(&mut bw, BLIND_SLOT_READ_AT + l, ad * en0 * ex);
        add_cell(&mut bw, BLIND_SLOT_NEG_AT + l, -(ad * eng0 * ex));
    }

    rhs += aa * (gate_evals[0] - const_a)
        + ab * (gate_evals[1] - const_b)
        + ac * (gate_evals[2] - const_c)
        + ad * gate_evals[3];
    (bw, rhs)
}

/// Linear form on `q_root` (`2^12` bits): `Σ_{rep<6} a_mod[rep] * Q * Qc[rep]`.
struct BlindQForm {
    a_mod: [Ext5; REPS],
}

impl BlindQForm {
    fn eval_bits(&self, q_bits: &[u64]) -> Ext5 {
        let mut acc = Ext5::ZERO;
        for rep in 0..REPS {
            let base = scale(self.a_mod[rep], Q as i128);
            for b in 0..Q_BITS {
                if bit_at(q_bits, rep * Q_BITS + b) {
                    acc += scale(base, 1i128 << b);
                }
            }
        }
        acc
    }
}

impl LinearForm for BlindQForm {
    fn num_weights(&self) -> usize {
        1 << Q_VARS
    }

    fn absorb<T: WordChannel>(&self, tr: &mut T) {
        tr.absorb_field(b"mldsa65-dovetail-blind/q-form", &self.a_mod);
    }

    fn weights(&self) -> Vec<Ext5> {
        let mut w = vec![Ext5::ZERO; 1 << Q_VARS];
        for rep in 0..REPS {
            let base = scale(self.a_mod[rep], Q as i128);
            for b in 0..Q_BITS {
                w[rep * Q_BITS + b] = scale(base, 1i128 << b);
            }
        }
        w
    }

    fn weight_at(&self, z: &[Ext5]) -> Ext5 {
        let eq6 = eq_table(&z[..6]);
        let eq6_hi = eq_table(&z[6..Q_VARS]);
        let mut acc = Ext5::ZERO;
        for rep in 0..REPS {
            let base = scale(self.a_mod[rep], Q as i128);
            for b in 0..Q_BITS {
                let cell = rep * Q_BITS + b;
                acc += scale(base, 1i128 << b) * eq6[cell & 63] * eq6_hi[cell >> 6];
            }
        }
        acc
    }
}

/// Single-record linear form for [`DovetailBlindLinked`]: `MlDsaForm` (base) + blind cell weights.
struct BlindMlDsaForm<'a> {
    lift: HashLift,
    xi: Ext5,
    alpha: Ext5,
    a_mod: [Ext5; REPS],
    shared: SharedLambda,
    key: &'a KeyCong,
    blind_w: Vec<Ext5>,
}

impl LinearForm for BlindMlDsaForm<'_> {
    fn num_weights(&self) -> usize {
        1 << RECORD_VARS
    }

    fn absorb<T: WordChannel>(&self, tr: &mut T) {
        tr.absorb_bytes(b"mldsa65-dovetail-blind/form", &self.lift.descriptor());
        tr.absorb_field(b"mldsa65-dovetail-blind/form-chals", &[self.xi, self.alpha]);
    }

    fn weights(&self) -> Vec<Ext5> {
        let mut w = vec![Ext5::ZERO; 1 << RECORD_VARS];
        self.lift.fill(&mut w);
        let key_z = key_lambda_z(&self.a_mod, self.key);
        let zw = &weights().z;
        let mut put = |at: usize, tw: &[u64], l: Ext5| {
            for (k, &x) in tw.iter().enumerate() {
                w[at + k] += l.mul_base(Fp::new(x));
            }
        };
        for_each_shared_word(&self.shared, &mut put);
        for (m, &l) in key_z.iter().enumerate() {
            put(Z_AT + Z_BITS * m, zw, l);
        }
        for (i, &bw) in self.blind_w.iter().enumerate() {
            w[BLIND_SIB_STREAM_AT + i] += bw;
        }
        w
    }

    fn weight_at(&self, z: &[Ext5]) -> Ext5 {
        let eq6 = eq_table(&z[..6]);
        let eq11 = eq_table(&z[6..RECORD_VARS]);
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
        let mut by_block = vec![Ext5::ZERO; eq11.len()];
        for_each_shared_word(&self.shared, |at, tw, l| pieces(at, tw, &mut |block, v| by_block[block] += l * v));
        for (i, &bw) in self.blind_w.iter().enumerate() {
            if bw != Ext5::ZERO {
                let cell = BLIND_SIB_STREAM_AT + i;
                by_block[cell >> 6] += bw * eq6[cell & 63];
            }
        }
        let shared = by_block.iter().zip(&eq11).fold(Ext5::ZERO, |acc, (&s, &e)| acc + s * e);
        let zw = &weights().z;
        let e_z: Vec<Ext5> = (0..L * N)
            .map(|m| {
                let mut e = Ext5::ZERO;
                pieces(Z_AT + Z_BITS * m, zw, &mut |block, v| e += eq11[block] * v);
                e
            })
            .collect();
        let keyed = (0..REPS).fold(Ext5::ZERO, |acc, rep| acc + self.a_mod[rep] * int_dot(&self.key.wz[rep], &e_z));
        self.lift.weight_at(z) + shared + keyed
    }
}

fn blind_powers(alpha: Ext5) -> Vec<Ext5> {
    let mut a = Vec::with_capacity(BLIND_TOTAL_IDENTITIES);
    let mut p = Ext5::ONE;
    for _ in 0..BLIND_TOTAL_IDENTITIES {
        a.push(p);
        p *= alpha;
    }
    a
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DovetailBlindError {
    Key,
    ContextLength,
    Signature,
    /// `SampleInBall(c_tilde)` did not complete in the first rate block (`128` candidates).
    SampleInBallOverflow,
    /// Base bit table Hamming weight exceeded the constant-weight padding window.
    PaddingOverflow,
    /// Commitment weight did not match the public constant (`BLIND_CONSTANT_WEIGHT` / `BLIND_Q_CONSTANT_WEIGHT`).
    Weight,
    /// Gate sum-check failed.
    GateSumcheck,
    Witness(WitnessError),
    Prove(ProveError),
    Batch(MlDsaBatchError),
    Codec,
}

/// Blinded-challenge `ML-DSA-65` Dovetail linked proof (`MLDB1`).
/// Carries neither `c_tilde` nor the module quotients `Q[0..6]` on the wire, and enforces exact
/// public constant Hamming weights on both `root` and `q_root`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DovetailBlindLinkedProof {
    pub tier: SecurityTier,
    pub root: OuterLab71Commitment,
    pub q_root: OuterLab71Commitment,
    pub gkr: GkrProof,
    pub reduction: ReductionProof,
    pub gate_sc: BlindGateSumcheckProof,
    pub c_prime: Vec<u64>,
    pub v_q_raw: Ext5,
    pub q_opening: OuterLab71Proof,
    pub opening: OuterLab71Proof,
}

impl DovetailBlindLinkedProof {
    pub fn to_bytes(&self) -> Vec<u8> {
        let root_bytes = self.root.to_wire_bytes();
        let q_root_bytes = self.q_root.to_wire_bytes();
        let gkr_bytes = self.gkr.to_bytes();
        let red_bytes = self.reduction.to_bytes();
        let gate_bytes = self.gate_sc.to_bytes();
        let lift_bytes = pack_lift(&self.c_prime);
        let q_open_bytes = self.q_opening.to_bytes();
        let open_bytes = self.opening.to_bytes();
        let mut out = Vec::with_capacity(
            6 + 4 + root_bytes.len() + 4 + q_root_bytes.len() + 4 + gkr_bytes.len()
                + red_bytes.len() + gate_bytes.len() + lift_bytes.len() + EXT_BYTES
                + 4 + q_open_bytes.len() + open_bytes.len(),
        );
        out.extend_from_slice(DOVETAIL_BLIND_WIRE_MAGIC);
        out.push(self.tier as u8);
        out.extend_from_slice(&(root_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(&root_bytes);
        out.extend_from_slice(&(q_root_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(&q_root_bytes);
        out.extend_from_slice(&(gkr_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(&gkr_bytes);
        out.extend_from_slice(&red_bytes);
        out.extend_from_slice(&gate_bytes);
        out.extend_from_slice(&lift_bytes);
        out.extend_from_slice(&self.v_q_raw.to_bytes());
        out.extend_from_slice(&(q_open_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(&q_open_bytes);
        out.extend_from_slice(&open_bytes);
        out
    }

    pub fn from_bytes(expected_tier: SecurityTier, bytes: &[u8]) -> Option<Self> {
        if bytes.len() < 10 || &bytes[..5] != DOVETAIL_BLIND_WIRE_MAGIC {
            return None;
        }
        let tier = SecurityTier::from_u8(bytes[5])?;
        if tier != expected_tier {
            return None;
        }
        let mut rest = &bytes[6..];
        let params = linked_params(tier);
        let q_params = blind_q_params(tier);

        let root_len = u32::from_le_bytes(rest.get(..4)?.try_into().ok()?) as usize;
        rest = &rest[4..];
        let root = OuterLab71Commitment::from_wire_bytes(params.b_ntt.len(), rest.get(..root_len)?)?;
        rest = &rest[root_len..];

        let q_root_len = u32::from_le_bytes(rest.get(..4)?.try_into().ok()?) as usize;
        rest = &rest[4..];
        let q_root = OuterLab71Commitment::from_wire_bytes(q_params.b_ntt.len(), rest.get(..q_root_len)?)?;
        rest = &rest[q_root_len..];

        let gkr_len = u32::from_le_bytes(rest.get(..4)?.try_into().ok()?) as usize;
        rest = &rest[4..];
        let gkr = GkrProof::from_bytes(rest.get(..gkr_len)?)?;
        rest = &rest[gkr_len..];

        let red_len = 40 * (3 + 2 * RECORD_VARS + 1);
        let reduction = ReductionProof::from_bytes(rest.get(..red_len)?, 3, 0, RECORD_VARS)?;
        rest = &rest[red_len..];

        let (gate_bytes, rest) = rest.split_at_checked(BlindGateSumcheckProof::WIRE_BYTES)?;
        let gate_sc = BlindGateSumcheckProof::from_bytes(gate_bytes)?;

        let (lift_bytes, rest) = rest.split_at_checked(lift_wire_bytes::<TowerHash>())?;
        let c_prime = unpack_lift::<TowerHash>(lift_bytes)?;

        let (vq_bytes, mut rest) = rest.split_at_checked(EXT_BYTES)?;
        let v_q_raw = Ext5::from_canonical_bytes(vq_bytes)?;

        let q_open_len = u32::from_le_bytes(rest.get(..4)?.try_into().ok()?) as usize;
        rest = &rest[4..];
        let q_opening = OuterLab71Proof::from_bytes(q_params, ColumnKind::Bit, rest.get(..q_open_len)?)?;
        rest = &rest[q_open_len..];

        let opening = OuterLab71Proof::from_bytes(params, ColumnKind::Bit, rest)?;
        Some(Self { tier, root, q_root, gkr, reduction, gate_sc, c_prime, v_q_raw, q_opening, opening })
    }
}

pub struct DovetailBlindCommitted {
    tier: SecurityTier,
    params: &'static OuterLab71Params,
    q_params: &'static OuterLab71Params,
    key: Arc<KeyData>,
    rec_layout: RecordLayout,
    publics: [State; 2 + CHAIN],
    public_outs: [State; 2 + CHAIN],
    stmt_digest: [u8; 32],
    prefix_blocks: [u128; 4],
    shared_blocks: [u128; LINK_BLOCKS],
    masks: [u128; LINK_REPS],
    blinder_seed: [u8; 32],
    c_poly: [i32; N],
    bits: Vec<u64>,
    state: OuterLab71ProverState,
    transcript: BinTranscript,
}

pub struct DovetailBlindPhase2 {
    inner: DovetailBlindCommitted,
    a: [[u128; LINK_BLOCKS]; LINK_REPS],
    link_challenge: [u8; 40],
    macs: [u128; LINK_REPS],
}

pub struct DovetailBlindLinked;

/// The `2^17`-cell table of a blinded-challenge presentation before any padding, and what its
/// statement and its prover read beside it.
struct BlindWitness {
    bits: Vec<u64>,
    /// `c = SampleInBall(c_tilde)`.
    c_poly: [i32; N],
    publics: Box<[State; 2 + CHAIN]>,
    public_outs: Box<[State; 2 + CHAIN]>,
    /// The hidden digest `e` as the two blocks the MAC reads.
    e_blocks: [u128; 2],
}

/// The witness table of a signature on the digest `e`: the base record, `e`, `mu` and the rest of
/// permutation 0's output, the MAC masks, and the committed `c_tilde` with its `SampleInBall` cells.
fn blind_witness(
    key: &Arc<KeyData>,
    ctx: &[u8],
    e: &[u8; 32],
    sig_bytes: &[u8],
    masks: &[u128; LINK_REPS],
) -> Result<BlindWitness, DovetailBlindError> {
    if ctx.len() > MAX_DOVETAIL_CTX_LEN {
        return Err(DovetailBlindError::ContextLength);
    }
    let m_prime = mldsa65::format_message(e, ctx).ok_or(DovetailBlindError::ContextLength)?;
    if !mldsa65::verify(&key.pk.bytes, e, ctx, sig_bytes) {
        return Err(DovetailBlindError::Signature);
    }
    let sig = Signature::from_bytes(sig_bytes).ok_or(DovetailBlindError::Signature)?;
    let pub_rec = PublicRecord::for_key(key, &m_prime, sig.c_tilde).ok_or(DovetailBlindError::Signature)?;
    let c_tilde = sig.c_tilde;
    let st = Statement::new(vec![pub_rec]);
    let mut bits = witness_table(&st, &[sig]).map_err(DovetailBlindError::Witness)?;

    // Hidden `e`, Perm 0 (`mu` + tail), and `MacLink` masks.
    let [e_lo, e_hi] = be32_to_lsb_u128s(e);
    for k in 0..128 {
        set_bit(&mut bits, LINK_E_AT + k, (e_lo >> k) & 1 == 1);
        set_bit(&mut bits, LINK_E_AT + 128 + k, (e_hi >> k) & 1 == 1);
    }
    let (publics, public_outs) = blind_linked_public_states(key, ctx);
    let mut perm0_state = publics[0];
    let e_byte_off = 66 + ctx.len();
    for (t_idx, &byte) in e.iter().enumerate() {
        let pos = e_byte_off + t_idx;
        perm0_state[pos / 8] ^= (byte as u64) << (8 * (pos % 8));
    }
    keccak_f(&mut perm0_state);
    for j in 0..STATE_BITS {
        let v = (perm0_state[j / 64] >> (j % 64)) & 1 == 1;
        if j < MU_BITS {
            set_bit(&mut bits, LINK_MU_AT + j, v);
        } else {
            set_bit(&mut bits, LINK_PERM0_TAIL_AT + j - MU_BITS, v);
        }
    }
    for r in 0..LINK_REPS {
        for t_bit in 0..128 {
            set_bit(&mut bits, LINK_MASK_AT + 128 * r + t_bit, (masks[r] >> t_bit) & 1 == 1);
        }
    }

    // Blind challenge cells (`c_tilde`, Perm 8 `SHAKE256(c_tilde, 136)`, Algorithm 29 `Cells`).
    let c_poly = fill_blind_challenge_cells(&mut bits, &c_tilde).ok_or(DovetailBlindError::SampleInBallOverflow)?;
    Ok(BlindWitness {
        bits,
        c_poly,
        publics: Box::new(publics),
        public_outs: Box::new(public_outs),
        e_blocks: [e_lo, e_hi],
    })
}

impl DovetailBlindLinked {
    /// Phase 1: commit the full blinded-challenge `ML-DSA-65` witness (`c_tilde`, `SampleInBall`
    /// trace cells, `e`, `mu`, `masks`, constant-weight pad) into `root` (`2^17` bits).
    pub fn commit_digest32(
        tier: SecurityTier,
        key: &Arc<KeyData>,
        ctx: &[u8],
        prefix_pair: &([u8; 32], [u8; 32]),
        e: &[u8; 32],
        sig_bytes: &[u8],
        masks: &[u128; LINK_REPS],
        blinder_seed: [u8; 32],
    ) -> Result<DovetailBlindCommitted, DovetailBlindError> {
        let BlindWitness { mut bits, c_poly, publics, public_outs, e_blocks: [e_lo, e_hi] } =
            blind_witness(key, ctx, e, sig_bytes, masks)?;

        // Constant Hamming-weight padding on the `2^17`-bit main table.
        if !pad_to_constant_weight(&mut bits, BLIND_PAD_AT, BLIND_PAD_BITS, BLIND_CONSTANT_WEIGHT as usize, &blinder_seed) {
            return Err(DovetailBlindError::PaddingOverflow);
        }

        let [p0_lo, p0_hi] = be32_to_lsb_u128s(&prefix_pair.0);
        let [p1_lo, p1_hi] = be32_to_lsb_u128s(&prefix_pair.1);
        let prefix_blocks = [p0_lo, p0_hi, p1_lo, p1_hi];
        let shared_blocks = [p0_lo, p0_hi, p1_lo, p1_hi, e_lo, e_hi];

        let params = linked_params(tier);
        let q_params = blind_q_params(tier);
        let state = commit_bits_packed(params, &bits, blinder_seed);
        let stmt_digest = blind_statement_digest(tier, key, ctx, prefix_pair);
        let rec_layout = blind_linked_digest32_layout(ctx.len());
        let (publics, public_outs) = (*publics, *public_outs);

        let mut transcript = BinTranscript::new(DOVETAIL_BLIND_PROTOCOL);
        transcript.absorb_header(b"mldsa65-dovetail-blind/stmt", &stmt_digest);
        transcript.absorb_header(b"mldsa65-dovetail-blind/root", &state.root.to_wire_bytes());

        Ok(DovetailBlindCommitted {
            tier,
            params,
            q_params,
            key: key.clone(),
            rec_layout,
            publics,
            public_outs,
            stmt_digest,
            prefix_blocks,
            shared_blocks,
            masks: *masks,
            blinder_seed,
            c_poly,
            bits,
            state,
            transcript,
        })
    }

    /// Verify a [`DovetailBlindLinkedProof`] against `external_root` and `macs`, returning the
    /// joint 40-byte `link_challenge`.
    pub fn verify_digest32(
        tier: SecurityTier,
        key: &Arc<KeyData>,
        ctx: &[u8],
        prefix_pair: &([u8; 32], [u8; 32]),
        external_root: &[u8],
        macs: &[u128; LINK_REPS],
        proof: &DovetailBlindLinkedProof,
    ) -> Result<[u8; 40], DovetailBlindError> {
        if ctx.len() > MAX_DOVETAIL_CTX_LEN {
            return Err(DovetailBlindError::ContextLength);
        }
        if proof.tier != tier {
            return Err(DovetailBlindError::Batch(MlDsaBatchError::Shape));
        }
        if proof.opening.weight != Some(BLIND_CONSTANT_WEIGHT)
            || proof.q_opening.weight != Some(BLIND_Q_CONSTANT_WEIGHT)
        {
            return Err(DovetailBlindError::Weight);
        }
        let params = linked_params(tier);
        let q_params = blind_q_params(tier);
        let stmt_digest = blind_statement_digest(tier, key, ctx, prefix_pair);

        let mut t = BinTranscript::new(DOVETAIL_BLIND_PROTOCOL);
        t.absorb_header(b"mldsa65-dovetail-blind/stmt", &stmt_digest);
        t.absorb_header(b"mldsa65-dovetail-blind/root", &proof.root.to_wire_bytes());
        t.absorb_header(b"mldsa65-dovetail-blind/external", external_root);
        let link_challenge = t.challenge_ext().to_bytes();
        let a = mac_challenges(&link_challenge);
        absorb_macs(&mut t, macs);
        let zeta = t.challenge_ext();

        let [p0_lo, p0_hi] = be32_to_lsb_u128s(&prefix_pair.0);
        let [p1_lo, p1_hi] = be32_to_lsb_u128s(&prefix_pair.1);
        let mac_claim = build_mac_record_claim(&[p0_lo, p0_hi, p1_lo, p1_hi], &a, macs, zeta);

        let rec_layout = blind_linked_digest32_layout(ctx.len());
        let (publics, public_outs) = blind_linked_public_states(key, ctx);
        let hb = HashBatch {
            rec: &rec_layout,
            records: 1,
            publics: &publics,
            public_outs: &public_outs,
            statement: &stmt_digest,
        };
        let (r_h, v_h) = verify_hash_with_extra(
            &proof.root,
            &hb,
            &proof.gkr,
            &proof.reduction,
            &mut t,
            &[mac_claim],
        )
        .map_err(|e| DovetailBlindError::Batch(MlDsaBatchError::Hash(e)))?;
        check_lift(&proof.c_prime, TowerHash(v_h))
            .map_err(|e| DovetailBlindError::Batch(MlDsaBatchError::Lift(e)))?;

        let beta = draw_beta(&mut t);
        let ww = shared_ww(&beta);
        let key_c = key_cong(key, &beta);

        t.absorb_header(b"mldsa65-dovetail-blind/q-root", &proof.q_root.to_wire_bytes());

        let rho_gate: [Ext5; GATE_VARS] = core::array::from_fn(|_| WordChannel::challenge::<Ext5>(&mut t));
        let r_x: [Ext5; 8] = core::array::from_fn(|_| WordChannel::challenge::<Ext5>(&mut t));
        let gamma_nz = WordChannel::challenge::<Ext5>(&mut t);
        let gamma_neg = WordChannel::challenge::<Ext5>(&mut t);
        let m_arr = blind_gate_weights_table(&rho_gate, gamma_nz, gamma_neg);
        let r_sc = verify_blind_gate_sumcheck(&m_arr, &proof.gate_sc, &mut t)
            .ok_or(DovetailBlindError::GateSumcheck)?;

        let r_h: Vec<TowerHash> = r_h.into_iter().map(TowerHash).collect();
        let chunks = lift_chunks(RECORD_VARS);
        let (xi, alpha) = draw_lift_chals(&mut t, &proof.c_prime);
        let pw_a = blind_powers(alpha);
        let a_mod: [Ext5; REPS] = core::array::from_fn(|rep| pw_a[M_HINT + 1 + rep]);

        t.absorb_field(b"mldsa65-dovetail-blind/v-q", &[proof.v_q_raw]);
        let q_form = BlindQForm { a_mod };
        verify_open_linear(
            q_params,
            &proof.q_root,
            &q_form,
            proof.v_q_raw,
            ColumnKind::Bit,
            None,
            &proof.q_opening,
            &mut t,
        )
        .map_err(|e| DovetailBlindError::Batch(MlDsaBatchError::Opening(e)))?;

        let e_lo = eq_table(&r_x[..4]);
        let e_hi = eq_table(&r_x[4..]);
        let eq_sc = eq_table(&r_sc);
        let (blind_w, blind_rhs) =
            build_blind_weights_and_rhs(&pw_a, &key_c, &e_lo, &e_hi, &eq_sc, &proof.gate_sc.evals);

        // `v_q = v_q_raw - Σ a_mod[rep] * Q * 2^35`.
        let mut mod_rhs = proof.v_q_raw;
        for rep in 0..REPS {
            let off = SIGMA as i128 * key_c.wz_sum[rep] - Q as i128 * QUOTIENT_BOUND as i128;
            mod_rhs += scale(a_mod[rep], off);
        }
        let v_main = lift_eval(&proof.c_prime, xi) + shared_rhs(&pw_a) + mod_rhs + blind_rhs;
        let main_form = BlindMlDsaForm {
            lift: HashLift::new(chunks, &r_h, xi),
            xi,
            alpha,
            a_mod,
            shared: shared_lambda(&pw_a, &ww),
            key: &key_c,
            blind_w,
        };
        verify_open_linear(
            params,
            &proof.root,
            &main_form,
            v_main,
            ColumnKind::Bit,
            None,
            &proof.opening,
            &mut t,
        )
        .map_err(|e| DovetailBlindError::Batch(MlDsaBatchError::Opening(e)))?;
        Ok(link_challenge)
    }
}

impl DovetailBlindCommitted {
    pub fn commitment_root_bytes(&self) -> Vec<u8> {
        self.state.root.to_wire_bytes()
    }

    pub fn draw_phase2(mut self, external_root: &[u8]) -> DovetailBlindPhase2 {
        self.transcript.absorb_header(b"mldsa65-dovetail-blind/external", external_root);
        let link_challenge = self.transcript.challenge_ext().to_bytes();
        let a = mac_challenges(&link_challenge);
        let macs: [u128; LINK_REPS] = core::array::from_fn(|r| {
            a[r].iter()
                .zip(&self.shared_blocks)
                .fold(self.masks[r], |acc, (&aj, &xj)| acc ^ gf128_mul_link(aj, xj))
        });
        DovetailBlindPhase2 { inner: self, a, link_challenge, macs }
    }
}

impl DovetailBlindPhase2 {
    pub fn link_challenge(&self) -> [u8; 40] {
        self.link_challenge
    }

    pub fn macs(&self) -> &[u128; LINK_REPS] {
        &self.macs
    }

    pub fn finish(mut self) -> Result<DovetailBlindLinkedProof, DovetailBlindError> {
        absorb_macs(&mut self.inner.transcript, &self.macs);
        let zeta = self.inner.transcript.challenge_ext();
        let mac_claim = build_mac_record_claim(&self.inner.prefix_blocks, &self.a, &self.macs, zeta);
        let hb = HashBatch {
            rec: &self.inner.rec_layout,
            records: 1,
            publics: &self.inner.publics,
            public_outs: &self.inner.public_outs,
            statement: &self.inner.stmt_digest,
        };
        let (gkr, reduction, r_h) = prove_hash_with_extra(
            &self.inner.state.root,
            &self.inner.bits,
            &hb,
            &mut self.inner.transcript,
            &[mac_claim],
        );

        let beta = draw_beta(&mut self.inner.transcript);
        let ww = shared_ww(&beta);
        let key_c = key_cong(&self.inner.key, &beta);

        // Compute exact unreduced `S_main[rep]` matching `blindLinearModule_iff`, then commit `Qc[0..6]`.
        let w = weights();
        let wp: Vec<i128> =
            (0..K * N).map(|k| read_word(&self.inner.bits, HINT_AT + CELL * k + WP_OFF, &w.wp) as i128).collect();
        let z: Vec<i128> =
            (0..L * N).map(|m| read_word(&self.inner.bits, Z_AT + Z_BITS * m, &w.z) as i128 - SIGMA as i128).collect();
        let mut q_bits = vec![0u64; (1 << Q_VARS) / 64];
        for rep in 0..REPS {
            let mut s = 0i128;
            for r in 0..K {
                for i in 0..N {
                    s += ww[rep][r][i] as i128 * wp[N * r + i];
                }
            }
            for sx in 0..L {
                for i in 0..N {
                    s += key_c.wz[rep][sx][i] as i128 * z[N * sx + i];
                }
            }
            for i in 0..N {
                if self.inner.c_poly[i] != 0 {
                    s += key_c.vt[rep][i] as i128 * self.inner.c_poly[i] as i128;
                }
            }
            debug_assert_eq!(s.rem_euclid(Q as i128), 0, "blind module equation must vanish mod q");
            let q_signed = s.div_euclid(Q as i128) as i64;
            if q_signed.unsigned_abs() >= QUOTIENT_BOUND as u64 {
                return Err(DovetailBlindError::Batch(MlDsaBatchError::Quotient));
            }
            let qc = (q_signed + QUOTIENT_BOUND) as u64;
            put_word(&mut q_bits, rep * Q_BITS, qc, Q_BITS);
        }
        let mut q_seed = [0u8; 32];
        shake256_parts(&[b"dsig-realcrypto/mldsa65-dovetail-blind/q-seed/v1", &self.inner.blinder_seed], &mut q_seed);
        let ok_q_pad = pad_to_constant_weight(
            &mut q_bits,
            Q_CELLS,
            (1 << Q_VARS) - Q_CELLS,
            BLIND_Q_CONSTANT_WEIGHT as usize,
            &q_seed,
        );
        debug_assert!(ok_q_pad);
        let q_state = commit_bits_packed(self.inner.q_params, &q_bits, q_seed);
        self.inner.transcript.absorb_header(b"mldsa65-dovetail-blind/q-root", &q_state.root.to_wire_bytes());

        // Gate sum-check for `Cells.Ok`.
        let rho_gate: [Ext5; GATE_VARS] =
            core::array::from_fn(|_| WordChannel::challenge::<Ext5>(&mut self.inner.transcript));
        let r_x: [Ext5; 8] =
            core::array::from_fn(|_| WordChannel::challenge::<Ext5>(&mut self.inner.transcript));
        let gamma_nz = WordChannel::challenge::<Ext5>(&mut self.inner.transcript);
        let gamma_neg = WordChannel::challenge::<Ext5>(&mut self.inner.transcript);
        let e_lo = eq_table(&r_x[..4]);
        let e_hi = eq_table(&r_x[4..]);
        let m_arr = blind_gate_weights_table(&rho_gate, gamma_nz, gamma_neg);
        let (a_arr, b_arr, c_arr, d_arr) = eval_blind_gates(&self.inner.bits, &e_lo, &e_hi);
        let (gate_sc, r_sc) =
            prove_blind_gate_sumcheck(m_arr, a_arr, b_arr, c_arr, d_arr, &mut self.inner.transcript);

        let r_h: Vec<TowerHash> = r_h.into_iter().map(TowerHash).collect();
        let chunks = lift_chunks(RECORD_VARS);
        let c_prime = lift_poly_chunks(chunks, &r_h, &self.inner.bits);
        let (xi, alpha) = draw_lift_chals(&mut self.inner.transcript, &c_prime);
        let pw_a = blind_powers(alpha);
        let a_mod: [Ext5; REPS] = core::array::from_fn(|rep| pw_a[M_HINT + 1 + rep]);

        let q_form = BlindQForm { a_mod };
        let v_q_raw = q_form.eval_bits(&q_bits);
        self.inner.transcript.absorb_field(b"mldsa65-dovetail-blind/v-q", &[v_q_raw]);
        let (_vq, q_opening) =
            prove_open_linear(self.inner.q_params, &q_state, &q_form, &mut self.inner.transcript)
                .map_err(DovetailBlindError::Prove)?;

        let eq_sc = eq_table(&r_sc);
        let (blind_w, _blind_rhs) =
            build_blind_weights_and_rhs(&pw_a, &key_c, &e_lo, &e_hi, &eq_sc, &gate_sc.evals);
        let main_form = BlindMlDsaForm {
            lift: HashLift::new(chunks, &r_h, xi),
            xi,
            alpha,
            a_mod,
            shared: shared_lambda(&pw_a, &ww),
            key: &key_c,
            blind_w,
        };
        let (_v, opening) =
            prove_open_linear(self.inner.params, &self.inner.state, &main_form, &mut self.inner.transcript)
                .map_err(DovetailBlindError::Prove)?;

        Ok(DovetailBlindLinkedProof {
            tier: self.inner.tier,
            root: self.inner.state.root,
            q_root: q_state.root,
            gkr,
            reduction,
            gate_sc,
            c_prime,
            v_q_raw,
            q_opening,
            opening,
        })
    }
}

mod zk;
pub use zk::{
    DOVETAIL_ZK_PROTOCOL, DovetailZkBlindLinked, DovetailZkBytes, DovetailZkCommitted, DovetailZkError, DovetailZkPhase2,
    DovetailZkProof, zk_params, zk_tape_bits,
};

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

    #[test]
    fn dovetail_linked_digest32_completeness_and_refusals() {
        let sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([0x42; 32]));
        let pk = sk.verifying_key().encode().as_slice().to_vec();
        let key = KeyData::new(&pk).unwrap();
        let e = [0xA5u8; 32];
        let ctx = b"DRGVC/MLDSA65/v1";
        let sig = sk.sign_deterministic(&e, ctx).unwrap().encode().as_slice().to_vec();
        let prefix = ([0x11u8; 32], [0x22u8; 32]);
        let masks = [0x1234_5678_9abc_def0_1122_3344_5566_7788u128, 0x99aabbcc_ddeeff00u128, 0xfeed_face_cafe_beefu128];
        let external = [0x77u8; 32];

        let p1 = DovetailLinked::commit_digest32(
            SecurityTier::Everyday80,
            &key,
            ctx,
            &prefix,
            &e,
            &sig,
            &masks,
            [0x33u8; 32],
        )
        .unwrap();
        let p2 = p1.draw_phase2(&external);
        let macs = *p2.macs();
        let expected_link = p2.link_challenge();
        let proof = p2.finish().unwrap();

        // Round-trip serialization and verification.
        let wire = proof.to_bytes();
        let decoded = DovetailLinkedProof::from_bytes(SecurityTier::Everyday80, &wire).unwrap();
        let link = DovetailLinked::verify_digest32(
            SecurityTier::Everyday80,
            &key,
            ctx,
            &prefix,
            &external,
            &macs,
            &decoded,
        )
        .unwrap();
        assert_eq!(link, expected_link);

        // Tampering with 1 MAC bit must fail.
        let mut bad_macs = macs;
        bad_macs[1] ^= 1;
        assert!(
            DovetailLinked::verify_digest32(
                SecurityTier::Everyday80,
                &key,
                ctx,
                &prefix,
                &external,
                &bad_macs,
                &decoded,
            )
            .is_err()
        );

        // Wrong external spine root must fail.
        let mut bad_ext = external;
        bad_ext[0] ^= 1;
        assert!(
            DovetailLinked::verify_digest32(
                SecurityTier::Everyday80,
                &key,
                ctx,
                &prefix,
                &bad_ext,
                &macs,
                &decoded,
            )
            .is_err()
        );

        // Wrong issuer public key must fail.
        let other_sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([0x43; 32]));
        let other_key = KeyData::new(other_sk.verifying_key().encode().as_slice()).unwrap();
        assert!(
            DovetailLinked::verify_digest32(
                SecurityTier::Everyday80,
                &other_key,
                ctx,
                &prefix,
                &external,
                &macs,
                &decoded,
            )
            .is_err()
        );
    }

    #[test]
    fn dovetail_blind_linked_completeness_and_refusals() {
        use dsig_field::poly::mle_eval;
        let sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([0x42; 32]));
        let pk = sk.verifying_key().encode().as_slice().to_vec();
        let key = KeyData::new(&pk).unwrap();
        let e = [0xA5u8; 32];
        let ctx = b"DRGVC/MLDSA65/v1";
        let sig = sk.sign_deterministic(&e, ctx).unwrap().encode().as_slice().to_vec();
        let prefix = ([0x11u8; 32], [0x22u8; 32]);
        let masks1 = [0x1234_5678_9abc_def0_1122_3344_5566_7788u128, 0x99aabbcc_ddeeff00u128, 0xfeed_face_cafe_beefu128];
        let masks2 = [0xaaaa_bbbb_cccc_dddd_1111_2222_3333_4444u128, 0x5555_6666_7777_8888u128, 0x1357_2468_ace0_bdf1u128];
        let external = [0x77u8; 32];

        // Verify `BlindMlDsaForm::weight_at` matches dense MLE and `BlindQForm::weight_at` matches dense MLE.
        let mut tr = BinTranscript::new(b"blind-form-test");
        let beta = draw_beta(&mut tr);
        let ww = shared_ww(&beta);
        let key_c = key_cong(&key, &beta);
        let r_h: Vec<TowerHash> = (0..RECORD_VARS).map(|_| TowerHash(tr.challenge_ext())).collect();
        let (xi, alpha) = (WordChannel::challenge::<Ext5>(&mut tr), WordChannel::challenge::<Ext5>(&mut tr));
        let pw_a = blind_powers(alpha);
        let a_mod: [Ext5; REPS] = core::array::from_fn(|rep| pw_a[M_HINT + 1 + rep]);
        let r_x: [Ext5; 8] = core::array::from_fn(|_| WordChannel::challenge::<Ext5>(&mut tr));
        let r_sc: [Ext5; GATE_VARS] = core::array::from_fn(|_| WordChannel::challenge::<Ext5>(&mut tr));
        let gate_evals: [Ext5; 4] = core::array::from_fn(|_| WordChannel::challenge::<Ext5>(&mut tr));
        let (blind_w, _) = build_blind_weights_and_rhs(&pw_a, &key_c, &eq_table(&r_x[..4]), &eq_table(&r_x[4..]), &eq_table(&r_sc), &gate_evals);
        let main_form = BlindMlDsaForm {
            lift: HashLift::new(lift_chunks(RECORD_VARS), &r_h, xi),
            xi,
            alpha,
            a_mod,
            shared: shared_lambda(&pw_a, &ww),
            key: &key_c,
            blind_w,
        };
        let dense_main = main_form.weights();
        let z_main: Vec<Ext5> = (0..RECORD_VARS).map(|_| WordChannel::challenge::<Ext5>(&mut tr)).collect();
        assert_eq!(main_form.weight_at(&z_main), mle_eval(&dense_main, &z_main));
        let q_form = BlindQForm { a_mod };
        let dense_q = q_form.weights();
        let z_q: Vec<Ext5> = (0..Q_VARS).map(|_| WordChannel::challenge::<Ext5>(&mut tr)).collect();
        assert_eq!(q_form.weight_at(&z_q), mle_eval(&dense_q, &z_q));

        // Prove twice with fresh masks & blinder seeds; neither wire carries `c_tilde` and both have exact constant weights.
        let p1 = DovetailBlindLinked::commit_digest32(
            SecurityTier::Everyday80,
            &key,
            ctx,
            &prefix,
            &e,
            &sig,
            &masks1,
            [0x33u8; 32],
        )
        .unwrap();
        let p2 = p1.draw_phase2(&external);
        let macs1 = *p2.macs();
        let expected_link = p2.link_challenge();
        let proof1 = p2.finish().unwrap();
        assert_eq!(proof1.opening.weight, Some(BLIND_CONSTANT_WEIGHT));
        assert_eq!(proof1.q_opening.weight, Some(BLIND_Q_CONSTANT_WEIGHT));

        let wire1 = proof1.to_bytes();
        let parsed_sig = Signature::from_bytes(&sig).unwrap();
        assert!(
            !wire1.windows(CTILDE_BYTES).any(|w| w == parsed_sig.c_tilde),
            "c_tilde must not appear on the blinded wire"
        );
        let decoded1 = DovetailBlindLinkedProof::from_bytes(SecurityTier::Everyday80, &wire1).unwrap();
        assert_eq!(decoded1, proof1);
        let link1 = DovetailBlindLinked::verify_digest32(
            SecurityTier::Everyday80,
            &key,
            ctx,
            &prefix,
            &external,
            &macs1,
            &decoded1,
        )
        .unwrap();
        assert_eq!(link1, expected_link);

        // Second show of the same credential: same constant weights, distinct roots & wire bytes.
        let q1 = DovetailBlindLinked::commit_digest32(
            SecurityTier::Everyday80,
            &key,
            ctx,
            &prefix,
            &e,
            &sig,
            &masks2,
            [0x44u8; 32],
        )
        .unwrap();
        let q2 = q1.draw_phase2(&external);
        let macs2 = *q2.macs();
        let proof2 = q2.finish().unwrap();
        assert_eq!(proof2.opening.weight, Some(BLIND_CONSTANT_WEIGHT));
        assert_eq!(proof2.q_opening.weight, Some(BLIND_Q_CONSTANT_WEIGHT));
        assert_ne!(proof1.root, proof2.root);
        assert_ne!(proof1.q_root, proof2.q_root);
        DovetailBlindLinked::verify_digest32(
            SecurityTier::Everyday80,
            &key,
            ctx,
            &prefix,
            &external,
            &macs2,
            &proof2,
        )
        .unwrap();

        // Refusal 1: tampered MAC bit.
        let mut bad_macs = macs1;
        bad_macs[2] ^= 1;
        assert!(
            DovetailBlindLinked::verify_digest32(
                SecurityTier::Everyday80,
                &key,
                ctx,
                &prefix,
                &external,
                &bad_macs,
                &decoded1,
            )
            .is_err()
        );

        // Refusal 2: tampered `v_q_raw`.
        let mut bad_vq = decoded1.clone();
        bad_vq.v_q_raw += Ext5::ONE;
        assert!(
            DovetailBlindLinked::verify_digest32(
                SecurityTier::Everyday80,
                &key,
                ctx,
                &prefix,
                &external,
                &macs1,
                &bad_vq,
            )
            .is_err()
        );

        // Refusal 3: tampered gate sum-check evaluation.
        let mut bad_gate = decoded1.clone();
        bad_gate.gate_sc.evals[0] += Ext5::ONE;
        assert_eq!(
            DovetailBlindLinked::verify_digest32(
                SecurityTier::Everyday80,
                &key,
                ctx,
                &prefix,
                &external,
                &macs1,
                &bad_gate,
            ),
            Err(DovetailBlindError::GateSumcheck)
        );

        // Refusal 4: non-constant Hamming weight rejected explicitly.
        let mut bad_weight = decoded1.clone();
        bad_weight.opening.weight = Some(BLIND_CONSTANT_WEIGHT - 1);
        assert_eq!(
            DovetailBlindLinked::verify_digest32(
                SecurityTier::Everyday80,
                &key,
                ctx,
                &prefix,
                &external,
                &macs1,
                &bad_weight,
            ),
            Err(DovetailBlindError::Weight)
        );

        // Refusal 5: wrong issuer public key.
        let other_sk = ExpandedSigningKey::<MlDsa65>::from_seed(&Seed::from([0x43; 32]));
        let other_key = KeyData::new(other_sk.verifying_key().encode().as_slice()).unwrap();
        assert!(
            DovetailBlindLinked::verify_digest32(
                SecurityTier::Everyday80,
                &other_key,
                ctx,
                &prefix,
                &external,
                &macs1,
                &decoded1,
            )
            .is_err()
        );
    }
}
