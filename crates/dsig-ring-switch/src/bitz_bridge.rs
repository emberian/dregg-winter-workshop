//! `BitzBridge`: prime-field (`Fp61` / `Ext5`) linear claims on a bit vector committed ONCE at
//! one bit per bit in the binary `BinPcs`, after BitZ (ePrint 2026/2141, §2.1 and §6), with the
//! published integer partial sums masked.
//!
//! # Statement
//!
//! A bit vector `bits in {0, 1}^N` (`N = 2^log_n`, index `i + l1 * j`) is committed in `BinPcs`
//! (one packed bit per bit, no `Fp61` codeword). For `r_p in Ext5^log_n` the bridge proves
//! `bits~(r_p) = v_p` over `Ext5 = Fp61[X] / (X^5 - X - 5)` and returns one `GF(2^320)`
//! multilinear claim on the same commitment, which the caller batches into the commitment's
//! single opening together with any binary-field claims (e.g. Keccak-GKR boundary claims).
//!
//! # Construction
//!
//! `eq(r_p, .) = u1 (x) u2` with `u1 = eq(r_p[..l1_vars])`, `u2 = eq(r_p[l1_vars..])`. Writing
//! `U1[i][k] in [0, p)` for the canonical integer of coordinate `k` of `u1[i]`, the honest
//! column sums `mu[j][k] = sum_i U1[i][k] bits[i, j]` are integers below `(p - 1) 2^l1_vars` and
//! `v_p = sum_j u2[j] * (sum_k pi(mu[j][k]) X^k)`.
//!
//! 1. **Masked integer round.** The prover commits (in a separate small `BinPcs` mask table) the
//!    bits of fresh integers `b[j][k] in [0, 2^kb)` and `e[c] in [0, 2^ke)`, and publishes
//!    `hat[j][k] = mu[j][k] + b[j][k]` and `R[c] = sum_{j,k} M(u2[j])[c][k] b[j][k] + p e[c]`
//!    (`M(a)` the `Fp`-matrix of multiplication by `a`, entries as canonical integers). The
//!    verifier checks `sum_j u2[j] (sum_k pi(hat[j][k]) X^k) - sum_c pi(R[c]) X^c = v_p`.
//!    Published BitZ reveals `mu` itself, i.e. every column's partial evaluation
//!    `<u1, bits[., j]>`; here the whole message `(hat, R)` is within statistical distance
//!    `(5 2^l2_vars + 5) 2^-MASK_SLACK_BITS` of a message built from `(r_p, v_p)` alone (see
//!    [`simulate_masked_round`]).
//! 2. **Integer claims in the exponent.** With `g` a generator of `GF(2^320)^*` (order
//!    `2^320 - 1`, certified by [`GENERATOR`]'s test against the full factorization) and every
//!    integer involved below `2^256`, `hat[j][k] = mu[j][k] + b[j][k]` holds over the integers iff
//!    `g^hat = prod_i ((g^U1[i][k] - 1) bits[i, j] + 1) * prod_t ((g^(2^t) - 1) b_t + 1)`, and the
//!    `R[c]` relation iff `g^R = prod_{j,k,t} ((g^(M[c][k] 2^t) - 1) b_t + 1) * prod_t ((g^(p 2^t) - 1) e_t + 1)`.
//!    Two batched grand-product GKRs ([`crate::bitz_gkr`]) prove all `5 l2` resp. `5` products.
//! 3. **Leaf reduction.** Each GKR ends in one multilinear claim on its leaf table; sumchecks
//!    with verifier-computable weights reduce them to one claim on the data commitment
//!    (returned to the caller) and one on the mask table (opened here).
//!
//! # Soundness
//!
//! The integer equalities follow from the exponent equalities because both sides are below the
//! order of `g`, and the verifier's `Ext5` check then gives `<u, bits> = v_p` exactly (no
//! fingerprinting: `p < (2^320 - 1) / l1` with ~250 bits of slack). The masks need no
//! well-formedness for soundness; any committed bits give a valid identity.
//!
//! # Zero knowledge
//!
//! The published integers `(hat, R)` are simulatable from `(r_p, v_p)`. Lean's
//! `Dsig.Crypto.BitzMaskedRound.bitz_masked_round_abort_distance` bounds the joint statistical
//! distance of the messages of [`masked_round`] and [`simulate_masked_round`] (including its
//! `None` outcome) by `(5 2^l2_vars + 5) 2^-MASK_SLACK_BITS`, over the model
//! `realView` / `simView` of the two functions. That is a statement about this one message,
//! not zero knowledge of the bridge.
//!
//! The composed bridge is **not** HVZK. Everything else in a [`BitzProof`] depends on the
//! committed bits and has no simulator:
//!
//! * `hat_gkr`: every layer's round polynomials and its two evaluations `V_m~(0, y*)`,
//!   `V_m~(1, y*)` of the product tree over the leaves `(g^U1 - 1) bits + 1`;
//! * `split[0]`, `data_rounds`, `bits_eval`: `GF(2)`-linear functionals of the data bits;
//! * the caller's `BinPcs` opening of the data table, and the data commitment itself (unsalted
//!   Merkle leaves of a deterministic codeword);
//! * `correction_gkr`, `split[1]`, `mask_rounds`, `mask_eval`, `mask_opening`: functions of the
//!   mask bits, which are tied to the witness through `hat = mu + b`.
//!
//! Closing this is designed in [`crate::bitz_zk`], whose status table says which parts exist:
//! the characteristic-2 masked sumcheck (`dsig_binfield::zk_sumcheck`), the masked GKR layers
//! ([`crate::bitz_gkr::prove_zk`]) and a hiding commitment for `GF(2^320)`-valued masks
//! (`dsig_binfield::zk_pcs`, `dsig_binfield::zk_masks`), the leaf reduction with blinding cells
//! ([`zk_leaf`]) and the hiding bit-table opening (`dsig_binfield::zk_bitpcs`) exist with tests
//! and per-component Lean simulators at fixed coins. The composed `prove`/`verify` does not
//! exist, no composed zero-knowledge theorem exists, and this bridge uses none of them. The
//! route designed to be zero knowledge for this claim is [`crate::prove_ring_switch`], which
//! commits every bit as an `Fp61` element. It is zero knowledge by construction; its composition
//! is not mechanised either.

use std::sync::OnceLock;

use dsig_binfield::pcs::{self, BinCommitment, BinPcsError, BinPcsParams, BinPcsProof};
use dsig_binfield::poly::{eq_table, mle_eval};
use dsig_binfield::{BinExt, BinTranscript, GF2_64};
use dsig_field::fp::P;
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{quadratic_message, quadratic_step};
use dsig_field::{Ext5, Fp, par};

use crate::bitz_gkr::{self, GrandProductProof};

mod sparse_gkr;
pub mod zk;
pub mod zk_leaf;

/// Statistical slack of the masks: the whole message `(hat, R)` of the masked round is within
/// `(5 2^l2_vars + 5) 2^-MASK_SLACK_BITS` of its simulation.
pub const MASK_SLACK_BITS: usize = 80;
/// Bits of the mask table's `t` (bit-of-integer) index: masks have at most 256 bits.
const T_VARS: usize = 8;
/// Bits of the mask table's `k` (coordinate) index: 5 coordinates padded to 8.
const K_VARS: usize = 3;
const COORDS: usize = 5;

/// `g = 1 + X Y`, a generator of `GF(2^320)^*`.
pub const GENERATOR: BinExt = BinExt([GF2_64(1), GF2_64(2), GF2_64(0), GF2_64(0), GF2_64(0)]);

/// The prime factorization of `2^320 - 1` (prime, exponent).
pub const ORDER_FACTORS: [(u128, u32); 16] = [
    (3, 1),
    (5, 2),
    (11, 1),
    (17, 1),
    (31, 1),
    (41, 1),
    (257, 1),
    (641, 1),
    (61681, 1),
    (65537, 1),
    (414721, 1),
    (3602561, 1),
    (6700417, 1),
    (4278255361, 1),
    (44479210368001, 1),
    (94455684953484563055991838558081, 1),
];

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BitzError {
    /// `log_n` too small (the data and mask tables need at least 13 variables) or a split
    /// outside the supported range.
    Params,
    Shape,
    /// A published integer is above its bound.
    Range,
    /// `sum_j u2[j] hat_j - R != v_p`.
    IntegerRound,
    HatProducts,
    CorrectionProducts,
    LeafSplit,
    DataSumcheck,
    MaskSumcheck,
    Pcs(BinPcsError),
}

impl From<BinPcsError> for BitzError {
    fn from(e: BinPcsError) -> Self {
        BitzError::Pcs(e)
    }
}

// ------------------------------------------------------------------------------------------------
// 256-bit integers
// ------------------------------------------------------------------------------------------------

/// A nonnegative integer below `2^256` (little-endian limbs).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct U256(pub [u64; 4]);

impl U256 {
    pub const ZERO: Self = Self([0; 4]);

    pub const fn from_u128(x: u128) -> Self {
        Self([x as u64, (x >> 64) as u64, 0, 0])
    }

    /// `self + rhs`, `None` on overflow.
    pub fn checked_add(self, rhs: Self) -> Option<Self> {
        let mut out = [0u64; 4];
        let mut carry = 0u64;
        for i in 0..4 {
            let (s1, c1) = self.0[i].overflowing_add(rhs.0[i]);
            let (s2, c2) = s1.overflowing_add(carry);
            out[i] = s2;
            carry = (c1 | c2) as u64;
        }
        (carry == 0).then_some(Self(out))
    }

    /// `self * m`, `None` on overflow.
    pub fn checked_mul_u64(self, m: u64) -> Option<Self> {
        let mut out = [0u64; 4];
        let mut carry = 0u128;
        for i in 0..4 {
            let v = self.0[i] as u128 * m as u128 + carry;
            out[i] = v as u64;
            carry = v >> 64;
        }
        (carry == 0).then_some(Self(out))
    }

    /// Number of significant bits.
    pub fn bits(&self) -> usize {
        (0..4).rev().find(|&i| self.0[i] != 0).map_or(0, |i| 64 * i + 64 - self.0[i].leading_zeros() as usize)
    }

    #[inline]
    pub fn bit(&self, t: usize) -> bool {
        (self.0[t / 64] >> (t % 64)) & 1 == 1
    }

    /// Canonical residue modulo `p`.
    pub fn to_fp(self) -> Fp {
        let two128 = Fp::from_u128(u128::MAX) + Fp::ONE;
        let lo = Fp::from_u128(self.0[0] as u128 | (self.0[1] as u128) << 64);
        let hi = Fp::from_u128(self.0[2] as u128 | (self.0[3] as u128) << 64);
        hi * two128 + lo
    }

    /// Uniform in `[0, 2^bits)`.
    pub fn random(rng: &mut XofRng, bits: usize) -> Self {
        let mut out = [0u64; 4];
        for (i, limb) in out.iter_mut().enumerate() {
            let take = bits.saturating_sub(64 * i).min(64);
            if take > 0 {
                let v = rng.next_u64();
                *limb = if take == 64 { v } else { v & ((1u64 << take) - 1) };
            }
        }
        Self(out)
    }

    pub fn to_bytes(self) -> [u8; 32] {
        let mut out = [0u8; 32];
        for i in 0..4 {
            out[8 * i..8 * i + 8].copy_from_slice(&self.0[i].to_le_bytes());
        }
        out
    }
}

// ------------------------------------------------------------------------------------------------
// Exponentiation in GF(2^320)^*
// ------------------------------------------------------------------------------------------------

/// `table[w][v] = g^(v * 2^(8 w))` for the 32 bytes of a 256-bit exponent.
fn g_table() -> &'static Vec<[BinExt; 256]> {
    static TABLE: OnceLock<Vec<[BinExt; 256]>> = OnceLock::new();
    TABLE.get_or_init(|| {
        let mut base = GENERATOR;
        let mut out = Vec::with_capacity(32);
        for _ in 0..32 {
            let mut row = [BinExt::ONE; 256];
            for v in 1..256 {
                row[v] = row[v - 1] * base;
            }
            base = row[255] * base;
            out.push(row);
        }
        out
    })
}

/// `g^e`.
pub fn g_pow(e: &U256) -> BinExt {
    let table = g_table();
    let mut acc = BinExt::ONE;
    for (w, row) in table.iter().enumerate() {
        let byte = (e.0[w / 8] >> (8 * (w % 8))) & 0xFF;
        if byte != 0 {
            acc *= row[byte as usize];
        }
    }
    acc
}

/// `g^e` for a 64-bit exponent.
pub fn g_pow_u64(e: u64) -> BinExt {
    let table = g_table();
    let mut acc = BinExt::ONE;
    for w in 0..8 {
        let byte = (e >> (8 * w)) & 0xFF;
        if byte != 0 {
            acc *= table[w][byte as usize];
        }
    }
    acc
}

fn pow_u128(mut b: BinExt, mut e: u128) -> BinExt {
    let mut r = BinExt::ONE;
    while e > 0 {
        if e & 1 == 1 {
            r *= b;
        }
        b = b.square();
        e >>= 1;
    }
    r
}

/// `x^((2^320 - 1) / q)` for the `skip`-th prime `q` of [`ORDER_FACTORS`] (`skip >= 16`: `x^(2^320 - 1)`).
pub fn cofactor_pow(x: BinExt, skip: usize) -> BinExt {
    let mut y = x;
    for (i, &(q, e)) in ORDER_FACTORS.iter().enumerate() {
        for _ in 0..if i == skip { e - 1 } else { e } {
            y = pow_u128(y, q);
        }
    }
    y
}

// ------------------------------------------------------------------------------------------------
// Parameters
// ------------------------------------------------------------------------------------------------

/// Shape of a bridge over a `2^log_n`-bit table.
#[derive(Clone, Debug, PartialEq)]
pub struct BitzParams {
    pub log_n: usize,
    pub l1_vars: usize,
    pub l2_vars: usize,
    /// Bits of each `b[j][k]` mask.
    pub kb: usize,
    /// Bits of each `e[c]` mask.
    pub ke: usize,
    /// Bound on the bits of every published `R[c]`.
    pub r_bits: usize,
    /// `BinPcs` of the mask table (`T_VARS + K_VARS + l2_vars` variables).
    pub mask_pcs: BinPcsParams,
}

impl BitzParams {
    /// The default split `l2_vars = max(3, (log_n - 6) / 2)`, which balances the verifier's
    /// `5 * 2^l1_vars` data exponentiations against its `25 * 2^l2_vars * kb` correction terms.
    pub fn new(log_n: usize) -> Result<Self, BitzError> {
        let l2 = (log_n.saturating_sub(6) / 2).max(3);
        Self::with_split(log_n, log_n.checked_sub(l2).ok_or(BitzError::Params)?)
    }

    pub fn with_split(log_n: usize, l1_vars: usize) -> Result<Self, BitzError> {
        if l1_vars < T_VARS || l1_vars > log_n || log_n < 13 {
            return Err(BitzError::Params);
        }
        let l2_vars = log_n - l1_vars;
        if l2_vars < 2 {
            return Err(BitzError::Params);
        }
        // `mu < (p - 1) 2^l1_vars < 2^(61 + l1_vars)`.
        let kb = 61 + l1_vars + MASK_SLACK_BITS;
        // `sum_{j,k} M mu < 5 2^l2_vars p (p - 1) 2^l1_vars`, quotient by `p` below `2^(64 + log_n)`.
        let ke = 64 + log_n + MASK_SLACK_BITS;
        let r_bits = (64 + l2_vars + kb).max(61 + ke) + 1;
        if kb > 1 << T_VARS || ke > 1 << T_VARS || r_bits > 256 || kb > 1 << l1_vars {
            return Err(BitzError::Params);
        }
        let mask_pcs = BinPcsParams::qrom_128(T_VARS + K_VARS + l2_vars)?;
        Ok(Self { log_n, l1_vars, l2_vars, kb, ke, r_bits, mask_pcs })
    }

    fn l1(&self) -> usize {
        1 << self.l1_vars
    }

    fn l2(&self) -> usize {
        1 << self.l2_vars
    }

    fn mask_vars(&self) -> usize {
        T_VARS + K_VARS + self.l2_vars
    }

    /// Where `e[c]` lives in the mask table: `(k, j)` with `k >= 5`.
    fn eps_slot(&self, c: usize) -> (usize, usize) {
        (COORDS + c / self.l2(), c % self.l2())
    }

    pub fn descriptor(&self) -> Vec<u8> {
        let mut out = b"dsig-rs/bitz/v1".to_vec();
        for x in [self.log_n, self.l1_vars, self.kb, self.ke, MASK_SLACK_BITS] {
            out.extend_from_slice(&(x as u64).to_le_bytes());
        }
        out.extend_from_slice(&self.mask_pcs.descriptor());
        out
    }
}

/// Serialized size of a [`BitzProof`] in bytes.
pub fn proof_bytes(p: &BitzProof) -> usize {
    32 * (p.hat.len() + p.correction.len())
        + 50
        + p.hat_gkr.byte_len()
        + p.correction_gkr.byte_len()
        + dsig_binfield::BIN_EXT_BYTES * (2 + 2 * p.data_rounds.len() + 1 + 2 * p.mask_rounds.len() + 1)
        + p.mask_opening.to_bytes().len()
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitzProof {
    /// `hat[j][k]` at index `5 j + k`.
    pub hat: Vec<U256>,
    pub correction: [U256; COORDS],
    pub mask_commitment: BinCommitment,
    pub hat_gkr: GrandProductProof,
    pub correction_gkr: GrandProductProof,
    /// `(data, blind)` halves of the hat-product leaf claim.
    pub split: [BinExt; 2],
    pub data_rounds: Vec<[BinExt; 2]>,
    pub bits_eval: BinExt,
    pub mask_rounds: Vec<[BinExt; 2]>,
    pub mask_eval: BinExt,
    pub mask_opening: BinPcsProof,
}

/// A multilinear evaluation claim `(point, value)` on the committed bit table.
pub type BitzClaim = (Vec<BinExt>, BinExt);

// ------------------------------------------------------------------------------------------------
// Public quantities shared by prover and verifier
// ------------------------------------------------------------------------------------------------

struct Public {
    u2: Vec<Ext5>,
    /// `g^U1[i][k]` at index `5 i + k`.
    g_u1: Vec<BinExt>,
    /// `U1[i][k]` at index `5 i + k`.
    u1_int: Vec<u64>,
    /// `M(u2[j])[c][k]` at index `(c * l2 + j) * 5 + k`.
    m_int: Vec<u64>,
    /// `g^(2^t)` for `t < 256`.
    sigma_g: Vec<BinExt>,
}

fn x_pow(k: usize) -> Ext5 {
    let mut c = [Fp::ZERO; COORDS];
    c[k] = Fp::ONE;
    Ext5(c)
}

impl Public {
    fn new(params: &BitzParams, r_p: &[Ext5]) -> Self {
        let u1 = eq_table(&r_p[..params.l1_vars]);
        let u2 = eq_table(&r_p[params.l1_vars..]);
        let u1_int: Vec<u64> = u1.iter().flat_map(|e| e.0.map(|c| c.value())).collect();
        let g_u1 = par::map_range(u1_int.len(), 1024, |x| g_pow_u64(u1_int[x]));
        let l2 = params.l2();
        let mut m_int = vec![0u64; COORDS * l2 * COORDS];
        for (j, &a) in u2.iter().enumerate() {
            for k in 0..COORDS {
                let col = a * x_pow(k);
                for c in 0..COORDS {
                    m_int[(c * l2 + j) * COORDS + k] = col.0[c].value();
                }
            }
        }
        let mut sigma_g = Vec::with_capacity(1 << T_VARS);
        let mut cur = GENERATOR;
        for _ in 0..1 << T_VARS {
            sigma_g.push(cur);
            cur = cur.square();
        }
        Self { u2, g_u1, u1_int, m_int, sigma_g }
    }

    /// `g^(M[c][k] * 2^t)` for `t < kb` at `((c * l2 + j) * 5 + k) * kb + t`.
    #[cfg(test)]
    fn correction_bases(&self, params: &BitzParams) -> Vec<BinExt> {
        let kb = params.kb;
        let rows = self.m_int.len();
        let mut out = vec![BinExt::ZERO; rows * kb];
        for_each_rows_mut(&mut out, kb, 64, |first, part| {
            for (r, chunk) in part.chunks_exact_mut(kb).enumerate() {
                let mut y = g_pow_u64(self.m_int[first + r]);
                for slot in chunk {
                    *slot = y;
                    y = y.square();
                }
            }
        });
        out
    }
}

/// Run `f(first_row, rows)` over contiguous whole rows (`width` entries each) of `data` in
/// parallel; at least `min_rows` rows per worker.
pub(super) fn for_each_rows_mut<T: Send>(data: &mut [T], width: usize, min_rows: usize, f: impl Fn(usize, &mut [T]) + Sync) {
    let rows = data.len() / width;
    let workers = par::threads().min(rows.div_ceil(min_rows.max(1))).max(1);
    if workers == 1 {
        f(0, data);
        return;
    }
    let per = rows.div_ceil(workers);
    std::thread::scope(|s| {
        for (k, part) in data.chunks_mut(per * width).enumerate() {
            let f = &f;
            s.spawn(move || f(k * per, part));
        }
    });
}

fn sigma_powers(x: BinExt, n: usize) -> Vec<BinExt> {
    let mut out = Vec::with_capacity(n);
    let mut cur = x;
    for _ in 0..n {
        out.push(cur);
        cur = cur.square();
    }
    out
}

fn ext_of(coords: &[U256]) -> Ext5 {
    Ext5(core::array::from_fn(|k| coords[k].to_fp()))
}

/// `sum_j u2[j] (sum_k pi(hat[j][k]) X^k) - sum_c pi(R[c]) X^c`.
fn integer_round_value(public: &Public, hat: &[U256], correction: &[U256; COORDS]) -> Ext5 {
    let acc = public.u2.iter().enumerate().fold(Ext5::ZERO, |acc, (j, &u)| acc + u * ext_of(&hat[COORDS * j..COORDS * j + COORDS]));
    acc - ext_of(correction)
}

fn bind(params: &BitzParams, r_p: &[Ext5], v_p: Ext5, t: &mut BinTranscript) {
    t.absorb(b"bitz/params", &params.descriptor());
    let mut bytes = Vec::with_capacity(40 * (r_p.len() + 1));
    r_p.iter().chain(core::iter::once(&v_p)).for_each(|e| bytes.extend_from_slice(&e.to_bytes()));
    t.absorb(b"bitz/claim", &bytes);
}

fn absorb_integers(t: &mut BinTranscript, hat: &[U256], correction: &[U256; COORDS]) {
    let mut bytes = Vec::with_capacity(32 * (hat.len() + COORDS));
    hat.iter().chain(correction.iter()).for_each(|x| bytes.extend_from_slice(&x.to_bytes()));
    t.absorb(b"bitz/integers", &bytes);
}

fn hat_outputs(params: &BitzParams, hat: &[U256]) -> Vec<BinExt> {
    let batch = (1 << K_VARS) * params.l2();
    par::map_range(batch, 64, |x| {
        let (k, j) = (x % (1 << K_VARS), x >> K_VARS);
        if k < COORDS { g_pow(&hat[COORDS * j + k]) } else { BinExt::ONE }
    })
}

fn correction_outputs(correction: &[U256; COORDS]) -> Vec<BinExt> {
    (0..1 << K_VARS).map(|c| if c < COORDS { g_pow(&correction[c]) } else { BinExt::ONE }).collect()
}

/// Degree-2 round message `(c0, c2)` of `sum_x w(x) v(x)` (`c1` implied by the claim), folding
/// in-place to minimize peak memory.
fn prove_sumcheck(mut w: Vec<BinExt>, mut v: Vec<BinExt>, label: &[u8], t: &mut BinTranscript) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
    let n = w.len().trailing_zeros() as usize;
    let mut rounds = Vec::with_capacity(n);
    let mut point = Vec::with_capacity(n);
    for _ in 0..n {
        let msg = quadratic_message(&w, &v);
        t.absorb_ext(label, &msg);
        let r = t.challenge_ext();
        rounds.push(msg);
        point.push(r);
        bitz_gkr::fold_in_place(&mut w, r);
        bitz_gkr::fold_in_place(&mut v, r);
    }
    (rounds, point, v[0])
}

/// [`prove_sumcheck`] when `v` is a packed bit array (`2^n` bits), avoiding materializing a
/// `2^n`-element `Vec<BinExt>` for Round 0.
fn prove_sumcheck_bits(mut w: Vec<BinExt>, bits: &[u64], label: &[u8], t: &mut BinTranscript) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
    let n = w.len().trailing_zeros() as usize;
    debug_assert_eq!(bits.len() * 64, 1 << n);
    let half = w.len() / 2;
    let (c0, c2) = par::fold_range(
        half,
        1 << 12,
        || (BinExt::ZERO, BinExt::ZERO),
        |(mut a0, mut a2), j| {
            let b0 = word_bit(bits, 2 * j);
            let b1 = word_bit(bits, 2 * j + 1);
            if b0 {
                a0 ^= w[2 * j];
            }
            if b0 ^ b1 {
                a2 ^= w[2 * j] ^ w[2 * j + 1];
            }
            (a0, a2)
        },
        |(x0, x2), (y0, y2)| (x0 ^ y0, x2 ^ y2),
    );
    let msg0 = [c0, c2];
    t.absorb_ext(label, &msg0);
    let r0 = t.challenge_ext();
    let one_plus_r0 = BinExt::ONE ^ r0;
    let v_next = par::map_range(half, 1 << 12, |j| {
        let b0 = word_bit(bits, 2 * j);
        let b1 = word_bit(bits, 2 * j + 1);
        match (b0, b1) {
            (false, false) => BinExt::ZERO,
            (true, false) => one_plus_r0,
            (false, true) => r0,
            (true, true) => BinExt::ONE,
        }
    });
    bitz_gkr::fold_in_place(&mut w, r0);
    let (mut rest_rounds, mut rest_point, eval) = prove_sumcheck(w, v_next, label, t);
    let mut rounds = Vec::with_capacity(n);
    rounds.push(msg0);
    rounds.append(&mut rest_rounds);
    let mut point = Vec::with_capacity(n);
    point.push(r0);
    point.append(&mut rest_point);
    (rounds, point, eval)
}

fn verify_sumcheck(mut claim: BinExt, rounds: &[[BinExt; 2]], vars: usize, label: &[u8], t: &mut BinTranscript) -> Option<(Vec<BinExt>, BinExt)> {
    if rounds.len() != vars {
        return None;
    }
    let mut point = Vec::with_capacity(vars);
    for &msg in rounds {
        t.absorb_ext(label, &msg);
        let r = t.challenge_ext();
        claim = quadratic_step(claim, msg, r);
        point.push(r);
    }
    Some((point, claim))
}

/// Split of the hat-product leaf point `(i, c, k, j)`.
struct HatPoint<'a> {
    i: &'a [BinExt],
    c: BinExt,
    k: &'a [BinExt],
    j: &'a [BinExt],
}

fn split_hat_point<'a>(params: &BitzParams, rho: &'a [BinExt]) -> HatPoint<'a> {
    let l1 = params.l1_vars;
    HatPoint { i: &rho[..l1], c: rho[l1], k: &rho[l1 + 1..l1 + 1 + K_VARS], j: &rho[l1 + 1 + K_VARS..] }
}

/// `h(i) = eq(rho_i, i) sum_{k < 5} eq(rho_k, k) (g^U1[i][k] - 1)`.
fn data_weight(public: &Public, hp: &HatPoint) -> Vec<BinExt> {
    let eq_i = eq_table(hp.i);
    let eq_k = eq_table(hp.k);
    par::map_range(eq_i.len(), 1024, |i| {
        let s = (0..COORDS).fold(BinExt::ZERO, |a, k| a ^ (eq_k[k] * (public.g_u1[COORDS * i + k] ^ BinExt::ONE)));
        eq_i[i] * s
    })
}

/// The tensor factors `(a(t), b(k), c(j))` of the blind half's weight:
/// `a(t) = eq(rho_i, t) (g^(2^t) - 1) [t < kb]`, `b(k) = eq(rho_k, k) [k < 5]`, `c(j) = eq(rho_j, j)`.
fn blind_factors(params: &BitzParams, public: &Public, hp: &HatPoint) -> (Vec<BinExt>, Vec<BinExt>, Vec<BinExt>) {
    let eq_i = eq_table(hp.i);
    let a = (0..1 << T_VARS).map(|t| if t < params.kb { eq_i[t] * (public.sigma_g[t] ^ BinExt::ONE) } else { BinExt::ZERO }).collect();
    let eq_k = eq_table(hp.k);
    let b = (0..1 << K_VARS).map(|k| if k < COORDS { eq_k[k] } else { BinExt::ZERO }).collect();
    (a, b, eq_table(hp.j))
}

/// Split of the correction-product leaf point `(t, k, j, c)`.
struct CorrPoint<'a> {
    t: &'a [BinExt],
    k: &'a [BinExt],
    j: &'a [BinExt],
    c: &'a [BinExt],
}

fn split_corr_point<'a>(params: &BitzParams, rho: &'a [BinExt]) -> CorrPoint<'a> {
    let (t, rest) = rho.split_at(T_VARS);
    let (k, rest) = rest.split_at(K_VARS);
    let (j, c) = rest.split_at(params.l2_vars);
    CorrPoint { t, k, j, c }
}

/// Dense mask-table weight `wB(t, k, j) = eq(rho, (t, k, j)) sum_{c < 5} eq(rho_c, c) (base_c(t, k, j) - 1)`,
/// computed directly from `g_m = g^(M[c, j, k])` (`250 KiB`) without materializing the `38 MiB` `bases` table.
fn correction_weight_from_roots(params: &BitzParams, g_m: &[BinExt], sigma_gp: &[BinExt], cp: &CorrPoint) -> Vec<BinExt> {
    let (eq_t, eq_k, eq_j, eq_c) = (eq_table(cp.t), eq_table(cp.k), eq_table(cp.j), eq_table(cp.c));
    let (l2, kb) = (params.l2(), params.kb);
    let mut out = vec![BinExt::ZERO; 1 << params.mask_vars()];
    for_each_rows_mut(&mut out, 1 << T_VARS, 8, |first_blk, part| {
        for (db, block) in part.chunks_exact_mut(1 << T_VARS).enumerate() {
            let blk = first_blk + db;
            let (k, j) = (blk & 7, blk >> K_VARS);
            let w_kj = eq_k[k] * eq_j[j];
            if k < COORDS {
                let mut ys: [BinExt; COORDS] = core::array::from_fn(|c| g_m[(c * l2 + j) * COORDS + k]);
                for t in 0..kb {
                    let mut s = BinExt::ZERO;
                    for c in 0..COORDS {
                        s ^= eq_c[c] * (ys[c] ^ BinExt::ONE);
                        ys[c] = ys[c].square();
                    }
                    block[t] = eq_t[t] * w_kj * s;
                }
            } else {
                let mut ec_sum = BinExt::ZERO;
                for (c, &ec) in eq_c.iter().enumerate().take(COORDS) {
                    if params.eps_slot(c) == (k, j) {
                        ec_sum ^= ec;
                    }
                }
                if ec_sum != BinExt::ZERO {
                    let scale = w_kj * ec_sum;
                    for t in 0..params.ke {
                        block[t] = eq_t[t] * scale * (sigma_gp[t] ^ BinExt::ONE);
                    }
                }
            }
        }
    });
    out
}

/// `wB~(r)` from the public data in `O(25 l2 kb)`.
fn correction_weight_eval(params: &BitzParams, public: &Public, cp: &CorrPoint, r: &[BinExt]) -> BinExt {
    let rc = CorrPoint { t: &r[..T_VARS], k: &r[T_VARS..T_VARS + K_VARS], j: &r[T_VARS + K_VARS..], c: &[] };
    let (eq_t, eq_rt) = (eq_table(cp.t), eq_table(rc.t));
    let at: Vec<BinExt> = eq_t.iter().zip(&eq_rt).map(|(&a, &b)| a * b).collect();
    let (eq_k, eq_rk) = (eq_table(cp.k), eq_table(rc.k));
    let (eq_j, eq_rj) = (eq_table(cp.j), eq_table(rc.j));
    let eq_c = eq_table(cp.c);
    let (l2, kb) = (params.l2(), params.kb);
    let sum_kb = at[..kb].iter().fold(BinExt::ZERO, |a, &x| a ^ x);
    let rows: Vec<BinExt> = par::map_range(COORDS * l2 * COORDS, 16, |row| {
        let (c, rest) = (row / (l2 * COORDS), row % (l2 * COORDS));
        let (j, k) = (rest / COORDS, rest % COORDS);
        let mut y = g_pow_u64(public.m_int[(c * l2 + j) * COORDS + k]);
        let mut acc = sum_kb;
        for &a in &at[..kb] {
            acc ^= a * y;
            y = y.square();
        }
        eq_c[c] * eq_k[k] * eq_rk[k] * eq_j[j] * eq_rj[j] * acc
    });
    let mut total = rows.into_iter().fold(BinExt::ZERO, |a, x| a ^ x);
    let mut y = g_pow_u64(P);
    let mut eps = at[..params.ke].iter().fold(BinExt::ZERO, |a, &x| a ^ x);
    for &a in &at[..params.ke] {
        eps ^= a * y;
        y = y.square();
    }
    for (c, &ec) in eq_c.iter().enumerate().take(COORDS) {
        let (k, j) = params.eps_slot(c);
        total ^= ec * eq_k[k] * eq_rk[k] * eq_j[j] * eq_rj[j] * eps;
    }
    total
}

#[inline]
fn word_bit(words: &[u64], idx: usize) -> bool {
    (words[idx / 64] >> (idx % 64)) & 1 == 1
}

// ------------------------------------------------------------------------------------------------
// Prover
// ------------------------------------------------------------------------------------------------

/// The witness-side integers of the masked round.
pub struct MaskedRound {
    pub mu: Vec<u128>,
    pub hat: Vec<U256>,
    pub correction: [U256; COORDS],
    pub masks: Vec<U256>,
    pub eps: [U256; COORDS],
}

/// Column sums `mu[j][k]` (index `5 j + k`) of `bits` under `U1`.
fn column_sums(params: &BitzParams, public: &Public, words: &[u64]) -> Vec<u128> {
    let (l1, l2) = (params.l1(), params.l2());
    let per_j: Vec<[u128; COORDS]> = par::map_range(l2, 1, |j| {
        let mut acc = [0u128; COORDS];
        for (w, &word) in words[l1 * j / 64..l1 * (j + 1) / 64].iter().enumerate() {
            let mut bits = word;
            while bits != 0 {
                let i = 64 * w + bits.trailing_zeros() as usize;
                for (k, a) in acc.iter_mut().enumerate() {
                    *a += public.u1_int[COORDS * i + k] as u128;
                }
                bits &= bits - 1;
            }
        }
        acc
    });
    per_j.into_iter().flatten().collect()
}

/// The masked integer round for fixed masks `b` (index `5 j + k`) and `e`.
fn masked_round_with(params: &BitzParams, public: &Public, words: &[u64], masks: Vec<U256>, eps: [U256; COORDS]) -> MaskedRound {
    let mu = column_sums(params, public, words);
    let hat: Vec<U256> = mu.iter().zip(&masks).map(|(&m, &b)| b.checked_add(U256::from_u128(m)).expect("hat < 2^256")).collect();
    let l2 = params.l2();
    let correction = core::array::from_fn(|c| {
        let mut acc = eps[c].checked_mul_u64(P).expect("p e < 2^256");
        for j in 0..l2 {
            for k in 0..COORDS {
                let term = masks[COORDS * j + k].checked_mul_u64(public.m_int[(c * l2 + j) * COORDS + k]).expect("M b < 2^256");
                acc = acc.checked_add(term).expect("R < 2^256");
            }
        }
        acc
    });
    MaskedRound { mu, hat, correction, masks, eps }
}

/// The masked integer round with fresh masks from `rng` (exposed for distribution tests).
pub fn masked_round(params: &BitzParams, words: &[u64], r_p: &[Ext5], rng: &mut XofRng) -> MaskedRound {
    let public = Public::new(params, r_p);
    let masks = (0..COORDS * params.l2()).map(|_| U256::random(rng, params.kb)).collect();
    let eps = core::array::from_fn(|_| U256::random(rng, params.ke));
    masked_round_with(params, &public, words, masks, eps)
}

/// A simulated integer round from the statement alone: `hat` uniform on `[0, 2^kb)` and
/// `R[c] = sum_{j,k} M[c][k] hat[j][k] - lift(v_p[c]) + p e'` with `e'` uniform on `[0, 2^ke)`.
///
/// The simulated `R[c]` is negative only when `e' = 0` and `sum M hat < lift(v_p[c])`; this
/// function returns `None` for that outcome (a `U256` cannot hold it). The real round never
/// produces a negative `R`, so the refusal is post-processing of the Lean simulator `simView`:
/// `Dsig.Crypto.BitzMaskedRound.bitz_masked_round_abort_distance` proves that every test accepts
/// this function's output and the real round's with probabilities at most
/// `(5 2^l2_vars + 5) 2^-MASK_SLACK_BITS` apart, the same bound as for `simView` itself.
/// The `expect`s are unreachable for parameters from [`BitzParams::with_split`], whose
/// `r_bits <= 256` check bounds every product and sum below `2^256`.
pub fn simulate_masked_round(params: &BitzParams, r_p: &[Ext5], v_p: Ext5, rng: &mut XofRng) -> Option<(Vec<U256>, [U256; COORDS])> {
    let public = Public::new(params, r_p);
    let l2 = params.l2();
    let hat: Vec<U256> = (0..COORDS * l2).map(|_| U256::random(rng, params.kb)).collect();
    let mut correction = [U256::ZERO; COORDS];
    for (c, slot) in correction.iter_mut().enumerate() {
        let mut h = U256::random(rng, params.ke).checked_mul_u64(P).expect("p e' < 2^256");
        for j in 0..l2 {
            for k in 0..COORDS {
                let term = hat[COORDS * j + k].checked_mul_u64(public.m_int[(c * l2 + j) * COORDS + k]).expect("M hat < 2^256");
                h = h.checked_add(term).expect("R < 2^256");
            }
        }
        *slot = sub_small(h, v_p.0[c].value())?;
    }
    Some((hat, correction))
}

fn sub_small(x: U256, s: u64) -> Option<U256> {
    let mut out = x.0;
    let (v, mut borrow) = out[0].overflowing_sub(s);
    out[0] = v;
    for limb in out.iter_mut().skip(1) {
        if !borrow {
            break;
        }
        let (v, b) = limb.overflowing_sub(1);
        *limb = v;
        borrow = b;
    }
    (!borrow).then_some(U256(out))
}

/// Mask table words: bit `t + 256 k + 2048 j` holds bit `t` of `b[j][k]` (`k < 5`) or of
/// `e[c]` at [`BitzParams::eps_slot`].
fn mask_words(params: &BitzParams, masks: &[U256], eps: &[U256; COORDS]) -> Vec<u64> {
    let mut words = vec![0u64; (1 << params.mask_vars()) / 64];
    let mut set = |t: usize, k: usize, j: usize| {
        let idx = t + (k << T_VARS) + (j << (T_VARS + K_VARS));
        words[idx / 64] |= 1 << (idx % 64);
    };
    for j in 0..params.l2() {
        for k in 0..COORDS {
            let b = masks[COORDS * j + k];
            (0..params.kb).filter(|&t| b.bit(t)).for_each(|t| set(t, k, j));
        }
    }
    for (c, e) in eps.iter().enumerate() {
        let (k, j) = params.eps_slot(c);
        (0..params.ke).filter(|&t| e.bit(t)).for_each(|t| set(t, k, j));
    }
    words
}

/// The value `bits~(r_p)` over `Ext5` of the packed table.
pub fn ext5_eval(params: &BitzParams, words: &[u64], r_p: &[Ext5]) -> Ext5 {
    let public = Public::new(params, r_p);
    let mu = column_sums(params, &public, words);
    let w: Vec<U256> = mu.iter().map(|&m| U256::from_u128(m)).collect();
    integer_round_value(&public, &w, &[U256::ZERO; COORDS])
}

/// Prove `bits~(r_p) = v_p` for the committed table `words` (`2^log_n` bits). Runs on a
/// transcript that has already bound the table's commitment. Returns `v_p`, the proof, and the
/// claim `(z, bits~(z))` the table's `BinPcs` opening must include.
pub fn prove(
    params: &BitzParams,
    words: &[u64],
    r_p: &[Ext5],
    rng: &mut XofRng,
    t: &mut BinTranscript,
) -> Result<(Ext5, BitzProof, BitzClaim), BitzError> {
    if r_p.len() != params.log_n || words.len() != (1 << params.log_n) / 64 {
        return Err(BitzError::Shape);
    }
    let public = Public::new(params, r_p);
    let masks = (0..COORDS * params.l2()).map(|_| U256::random(rng, params.kb)).collect();
    let eps = core::array::from_fn(|_| U256::random(rng, params.ke));
    let round = masked_round_with(params, &public, words, masks, eps);
    let v_p = integer_round_value(&public, &round.hat, &round.correction);
    prove_round(params, &public, words, r_p, v_p, round, t).map(|(p, c)| (v_p, p, c))
}

/// Hat-product leaves `(i, c, k, j)`, `i` low: `g^U1[i][k]` where the data bit `(i, j)` is set
/// (`c = 0`), `g^(2^i)` where the mask bit `(i, k, j)` is set (`c = 1`, `i < kb`), else 1.
#[cfg(test)]
fn hat_leaves(params: &BitzParams, public: &Public, words: &[u64], mwords: &[u64]) -> Vec<BinExt> {
    let (l1, kb) = (params.l1(), params.kb);
    let vars = params.l1_vars + 1 + K_VARS + params.l2_vars;
    par::map_range(1 << vars, 1 << 12, |x| {
        let i = x & (l1 - 1);
        let rest = x >> params.l1_vars;
        let (blind, k, j) = (rest & 1 == 1, (rest >> 1) & 7, rest >> (1 + K_VARS));
        if k >= COORDS {
            BinExt::ONE
        } else if !blind {
            if word_bit(words, i + l1 * j) { public.g_u1[COORDS * i + k] } else { BinExt::ONE }
        } else if i < kb && word_bit(mwords, i + (k << T_VARS) + (j << (T_VARS + K_VARS))) {
            public.sigma_g[i]
        } else {
            BinExt::ONE
        }
    })
}

/// Correction-product leaves `(t, k, j, c)`, `t` low: the base of `(c, t, k, j)` where the mask
/// bit `(t, k, j)` is set, else 1.
#[cfg(test)]
fn correction_leaves(params: &BitzParams, bases: &[BinExt], sigma_gp: &[BinExt], mwords: &[u64]) -> Vec<BinExt> {
    let (l2, kb, mvars) = (params.l2(), params.kb, params.mask_vars());
    par::map_range(1 << (mvars + K_VARS), 1 << 12, |x| {
        let m = x & ((1 << mvars) - 1);
        let c = x >> mvars;
        let (tt, k, j) = (m & 0xFF, (m >> T_VARS) & 7, m >> (T_VARS + K_VARS));
        if c >= COORDS || !word_bit(mwords, m) {
            return BinExt::ONE;
        }
        if k < COORDS {
            if tt < kb { bases[((c * l2 + j) * COORDS + k) * kb + tt] } else { BinExt::ONE }
        } else if params.eps_slot(c) == (k, j) && tt < params.ke {
            sigma_gp[tt]
        } else {
            BinExt::ONE
        }
    })
}

fn prove_round(
    params: &BitzParams,
    public: &Public,
    words: &[u64],
    r_p: &[Ext5],
    v_p: Ext5,
    round: MaskedRound,
    t: &mut BinTranscript,
) -> Result<(BitzProof, (Vec<BinExt>, BinExt)), BitzError> {
    let l1 = params.l1();
    bind(params, r_p, v_p, t);
    let mwords = mask_words(params, &round.masks, &round.eps);
    let (mask_commitment, mask_state) = pcs::commit(&params.mask_pcs, &mwords);
    t.absorb_digest(b"bitz/mask-root", &mask_commitment.root);
    absorb_integers(t, &round.hat, &round.correction);

    // Hat products (sparse streaming GKR: never materializes the `2^(l1 + 4 + l2)` leaf table).
    let claimed = hat_outputs(params, &round.hat);
    let (_, hat_gkr, (rho_a, _)) = sparse_gkr::prove_hat_gkr_plain(params, public, words, &mwords, claimed, t);

    // Correction products (sparse streaming GKR: never materializes `bases` or `correction_leaves`).
    let g_m = sparse_gkr::corr_base_roots(public);
    let sigma_gp = sigma_powers(g_pow_u64(P), 1 << T_VARS);
    let claimed = correction_outputs(&round.correction);
    let (_, correction_gkr, (rho_b, _)) = sparse_gkr::prove_corr_gkr_plain(params, &g_m, &sigma_gp, &mwords, claimed, t);

    // Split the hat leaf claim into its data and blind halves.
    let hp = split_hat_point(params, &rho_a);
    let h = data_weight(public, &hp);
    let eq_j = eq_table(hp.j);
    let mut b_rho = vec![BinExt::ZERO; l1];
    for (j, &e) in eq_j.iter().enumerate() {
        for (w, &word) in words[l1 * j / 64..l1 * (j + 1) / 64].iter().enumerate() {
            let mut bits = word;
            while bits != 0 {
                b_rho[64 * w + bits.trailing_zeros() as usize] ^= e;
                bits &= bits - 1;
            }
        }
    }
    let data_half = h.iter().zip(&b_rho).fold(BinExt::ONE, |a, (&x, &y)| a ^ (x * y));
    let (fa, fb, fc) = blind_factors(params, public, &hp);
    let blind_half = par::fold_range(
        params.l2(),
        4,
        || BinExt::ZERO,
        |mut acc, j| {
            let cj = fc[j];
            for (k, &bk) in fb.iter().enumerate().take(COORDS) {
                let bkcj = bk * cj;
                let base = (k << T_VARS) + (j << (T_VARS + K_VARS));
                let mut sum_t = BinExt::ZERO;
                for (tt, &at) in fa.iter().enumerate().take(params.kb) {
                    if word_bit(&mwords, base + tt) {
                        sum_t ^= at;
                    }
                }
                acc ^= bkcj * sum_t;
            }
            acc
        },
        |a, b| a ^ b,
    ) ^ BinExt::ONE;
    let split = [data_half, blind_half];
    t.absorb_ext(b"bitz/split", &split);

    // Data half -> one claim on the committed bits at (r_i, rho_j).
    let (data_rounds, r_i, bits_eval) = prove_sumcheck(h, b_rho, b"bitz/data-round", t);
    t.absorb_ext(b"bitz/bits-eval", &[bits_eval]);

    // Blind half and correction leaves -> one claim on the mask table (fused weight + bit-packed Round 0).
    let alpha = t.challenge_ext();
    let cp = split_corr_point(params, &rho_b);
    let mut weight = correction_weight_from_roots(params, &g_m, &sigma_gp, &cp);
    for (j, &cj) in fc.iter().enumerate() {
        let acj = alpha * cj;
        for (k, &bk) in fb.iter().enumerate().take(COORDS) {
            let scale = acj * bk;
            let base = (k << T_VARS) + (j << (T_VARS + K_VARS));
            for (tt, &at) in fa.iter().enumerate().take(params.kb) {
                weight[base + tt] ^= scale * at;
            }
        }
    }
    let (mask_rounds, r_m, mask_eval) = prove_sumcheck_bits(weight, &mwords, b"bitz/mask-round", t);
    t.absorb_ext(b"bitz/mask-eval", &[mask_eval]);
    let mask_opening = pcs::open(&params.mask_pcs, &mask_state, &[(r_m, mask_eval)], t)?;

    let point: Vec<BinExt> = r_i.into_iter().chain(hp.j.iter().copied()).collect();
    let proof = BitzProof {
        hat: round.hat,
        correction: round.correction,
        mask_commitment,
        hat_gkr,
        correction_gkr,
        split,
        data_rounds,
        bits_eval,
        mask_rounds,
        mask_eval,
        mask_opening,
    };
    Ok((proof, (point, bits_eval)))
}

// ------------------------------------------------------------------------------------------------
// Verifier
// ------------------------------------------------------------------------------------------------

/// Verify a [`prove`] transcript for the claim `bits~(r_p) = v_p`. Returns the claim `(z, value)`
/// on the data table that the caller's `BinPcs` opening of the table must include.
#[must_use = "returned data-table claim must be discharged against the BinPcs commitment"]
pub fn verify(
    params: &BitzParams,
    r_p: &[Ext5],
    v_p: Ext5,
    proof: &BitzProof,
    t: &mut BinTranscript,
) -> Result<(Vec<BinExt>, BinExt), BitzError> {
    let (l2, kb) = (params.l2(), params.kb);
    if r_p.len() != params.log_n || proof.hat.len() != COORDS * l2 {
        return Err(BitzError::Shape);
    }
    if proof.hat.iter().any(|h| h.bits() > kb + 1) || proof.correction.iter().any(|r| r.bits() > params.r_bits) {
        return Err(BitzError::Range);
    }
    let public = Public::new(params, r_p);
    if integer_round_value(&public, &proof.hat, &proof.correction) != v_p {
        return Err(BitzError::IntegerRound);
    }
    bind(params, r_p, v_p, t);
    t.absorb_digest(b"bitz/mask-root", &proof.mask_commitment.root);
    absorb_integers(t, &proof.hat, &proof.correction);

    let hat_prod_vars = params.l1_vars + 1;
    let hat_batch_vars = K_VARS + params.l2_vars;
    let (rho_a, lambda_a) =
        bitz_gkr::verify(&hat_outputs(params, &proof.hat), hat_batch_vars, hat_prod_vars, b"bitz/hat-gkr", &proof.hat_gkr, t)
            .ok_or(BitzError::HatProducts)?;
    let mvars = params.mask_vars();
    let (rho_b, lambda_b) =
        bitz_gkr::verify(&correction_outputs(&proof.correction), K_VARS, mvars, b"bitz/correction-gkr", &proof.correction_gkr, t)
            .ok_or(BitzError::CorrectionProducts)?;

    let hp = split_hat_point(params, &rho_a);
    let [data_half, blind_half] = proof.split;
    if data_half ^ (hp.c * (data_half ^ blind_half)) != lambda_a {
        return Err(BitzError::LeafSplit);
    }
    t.absorb_ext(b"bitz/split", &proof.split);

    let (r_i, final_d) = verify_sumcheck(data_half ^ BinExt::ONE, &proof.data_rounds, params.l1_vars, b"bitz/data-round", t)
        .ok_or(BitzError::Shape)?;
    let h_at = mle_eval(&data_weight(&public, &hp), &r_i);
    if h_at * proof.bits_eval != final_d {
        return Err(BitzError::DataSumcheck);
    }
    t.absorb_ext(b"bitz/bits-eval", &[proof.bits_eval]);

    let alpha = t.challenge_ext();
    let claim = (alpha * (blind_half ^ BinExt::ONE)) ^ lambda_b ^ BinExt::ONE;
    let (r_m, final_m) = verify_sumcheck(claim, &proof.mask_rounds, mvars, b"bitz/mask-round", t).ok_or(BitzError::Shape)?;
    let (fa, fb, fc) = blind_factors(params, &public, &hp);
    let blind_at = mle_eval(&fa, &r_m[..T_VARS]) * mle_eval(&fb, &r_m[T_VARS..T_VARS + K_VARS]) * mle_eval(&fc, &r_m[T_VARS + K_VARS..]);
    let cp = split_corr_point(params, &rho_b);
    let corr_at = correction_weight_eval(params, &public, &cp, &r_m);
    if ((alpha * blind_at) ^ corr_at) * proof.mask_eval != final_m {
        return Err(BitzError::MaskSumcheck);
    }
    t.absorb_ext(b"bitz/mask-eval", &[proof.mask_eval]);
    pcs::verify(&params.mask_pcs, &proof.mask_commitment, &[(r_m, proof.mask_eval)], &proof.mask_opening, t)?;
    let point: Vec<BinExt> = r_i.into_iter().chain(hp.j.iter().copied()).collect();
    Ok((point, proof.bits_eval))
}

// ------------------------------------------------------------------------------------------------
// Standalone opening: commit the bits once in BinPcs and open the Ext5 claim
// ------------------------------------------------------------------------------------------------

const OPENING_PROTOCOL: &[u8] = b"dsig-rs/bitz-opening/v1";

/// A `BinPcs` commitment of a bit vector with one `Ext5` evaluation opened through the bridge.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BitzOpening {
    pub commitment: BinCommitment,
    pub bitz: BitzProof,
    pub opening: BinPcsProof,
}

impl BitzOpening {
    pub fn byte_len(&self) -> usize {
        50 + proof_bytes(&self.bitz) + self.opening.to_bytes().len()
    }
}

/// Commit `words` (`2^log_n` packed bits) in `BinPcs` at the 128-bit QROM target and open
/// `bits~(r_p)` over `Ext5`. Returns `(v_p, opening)`.
pub fn commit_and_open(params: &BitzParams, words: &[u64], r_p: &[Ext5], rng: &mut XofRng) -> Result<(Ext5, BitzOpening), BitzError> {
    let data_pcs = BinPcsParams::qrom_128(params.log_n)?;
    let (commitment, state) = pcs::commit(&data_pcs, words);
    let mut t = BinTranscript::new(OPENING_PROTOCOL);
    t.absorb_digest(b"bitz/data-root", &commitment.root);
    let (v_p, bitz, claim) = prove(params, words, r_p, rng, &mut t)?;
    let opening = pcs::open(&data_pcs, &state, &[claim], &mut t)?;
    Ok((v_p, BitzOpening { commitment, bitz, opening }))
}

/// Verify [`commit_and_open`].
pub fn verify_opening(params: &BitzParams, r_p: &[Ext5], v_p: Ext5, op: &BitzOpening) -> Result<(), BitzError> {
    let data_pcs = BinPcsParams::qrom_128(params.log_n)?;
    let mut t = BinTranscript::new(OPENING_PROTOCOL);
    t.absorb_digest(b"bitz/data-root", &op.commitment.root);
    let claim = verify(params, r_p, v_p, &op.bitz, &mut t)?;
    pcs::verify(&data_pcs, &op.commitment, &[claim], &op.opening, &mut t)?;
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn random_words(log_n: usize, seed: u8) -> Vec<u64> {
        let mut rng = XofRng::from_seed([seed; 32]);
        (0..(1 << log_n) / 64).map(|_| rng.next_u64()).collect()
    }

    fn point(log_n: usize, seed: u8) -> Vec<Ext5> {
        let mut rng = XofRng::from_seed([seed ^ 0x5a; 32]);
        (0..log_n).map(|_| rng.ext5()).collect()
    }

    /// Reference `bits~(r_p)` by plain multilinear evaluation over `Ext5`.
    fn reference_eval(words: &[u64], r_p: &[Ext5]) -> Ext5 {
        let vals: Vec<Ext5> = (0..64 * words.len()).map(|i| if word_bit(words, i) { Ext5::ONE } else { Ext5::ZERO }).collect();
        dsig_field::poly::mle_eval(&vals, r_p)
    }

    #[test]
    fn generator_has_full_order() {
        assert_eq!(cofactor_pow(GENERATOR, usize::MAX), BinExt::ONE);
        for i in 0..ORDER_FACTORS.len() {
            assert_ne!(cofactor_pow(GENERATOR, i), BinExt::ONE, "g^((2^320-1)/q_{i}) = 1");
        }
        // The factor table multiplies out to exactly 2^320 - 1.
        let mut acc = [0u64; 6];
        acc[0] = 1;
        for &(q, e) in &ORDER_FACTORS {
            for _ in 0..e {
                let (lo, hi) = (q as u64 as u128, (q >> 64) as u64 as u128);
                let mut out = [0u64; 6];
                for i in 0..6 {
                    let a = acc[i] as u128;
                    let p0 = a * lo;
                    let p1 = a * hi;
                    let mut add = |at: usize, v: u128| {
                        let mut carry = v;
                        let mut k = at;
                        while carry != 0 && k < 6 {
                            let s = out[k] as u128 + (carry & u64::MAX as u128);
                            out[k] = s as u64;
                            carry = (carry >> 64) + (s >> 64);
                            k += 1;
                        }
                    };
                    add(i, p0);
                    add(i + 1, p1);
                }
                acc = out;
            }
        }
        assert_eq!(acc, [u64::MAX, u64::MAX, u64::MAX, u64::MAX, u64::MAX, 0]);
        assert_eq!(g_pow(&U256::from_u128(1 << 100)), pow_u128(GENERATOR, 1 << 100));
        assert_eq!(g_pow_u64(P), pow_u128(GENERATOR, P as u128));
    }

    #[test]
    fn bitz_opening_roundtrip() {
        let log_n = 13;
        let params = BitzParams::new(log_n).unwrap();
        let words = random_words(log_n, 1);
        let r_p = point(log_n, 1);
        let mut rng = XofRng::from_seed([9; 32]);
        let (v_p, op) = commit_and_open(&params, &words, &r_p, &mut rng).unwrap();
        assert_eq!(v_p, reference_eval(&words, &r_p));
        assert_eq!(v_p, ext5_eval(&params, &words, &r_p));
        verify_opening(&params, &r_p, v_p, &op).unwrap();
        // Wrong claimed value.
        assert_eq!(verify_opening(&params, &r_p, v_p + Ext5::ONE, &op), Err(BitzError::IntegerRound));
    }

    /// Run the prover on a (possibly lied) masked round and the standalone opening around it.
    fn open_round(params: &BitzParams, words: &[u64], r_p: &[Ext5], round: MaskedRound) -> (Ext5, BitzOpening) {
        let public = Public::new(params, r_p);
        let v_p = integer_round_value(&public, &round.hat, &round.correction);
        let data_pcs = BinPcsParams::qrom_128(params.log_n).unwrap();
        let (commitment, state) = pcs::commit(&data_pcs, words);
        let mut t = BinTranscript::new(OPENING_PROTOCOL);
        t.absorb_digest(b"bitz/data-root", &commitment.root);
        let (bitz, claim) = prove_round(params, &public, words, r_p, v_p, round, &mut t).unwrap();
        let opening = pcs::open(&data_pcs, &state, &[claim], &mut t).unwrap();
        (v_p, BitzOpening { commitment, bitz, opening })
    }

    /// #tooth: lies about one `hat` or one `R` that keep the integer round valid (a shift by `p`)
    /// pass the verifier's `Ext5` check; a prover that publishes them and runs the GKR on the
    /// asserted products is rejected by the hat products resp. the correction products. The same
    /// round without the lie verifies.
    #[test]
    fn tooth_integer_lies_pass_mod_p_and_fail_in_the_exponent() {
        let log_n = 13;
        let params = BitzParams::new(log_n).unwrap();
        let words = random_words(log_n, 2);
        let r_p = point(log_n, 2);
        let honest = || masked_round(&params, &words, &r_p, &mut XofRng::from_seed([1; 32]));
        let true_v = ext5_eval(&params, &words, &r_p);
        let shift = U256::from_u128(P as u128);

        let (v_p, op) = open_round(&params, &words, &r_p, honest());
        assert_eq!(v_p, true_v);
        verify_opening(&params, &r_p, v_p, &op).unwrap();

        let mut lie = honest();
        lie.hat[3] = lie.hat[3].checked_add(shift).unwrap();
        let (v_p, op) = open_round(&params, &words, &r_p, lie);
        assert_eq!(v_p, true_v, "the hat mutant passes the Ext5 check");
        assert_eq!(verify_opening(&params, &r_p, v_p, &op), Err(BitzError::HatProducts));

        let mut lie = honest();
        lie.correction[2] = lie.correction[2].checked_add(shift).unwrap();
        let (v_p, op) = open_round(&params, &words, &r_p, lie);
        assert_eq!(v_p, true_v, "the R mutant passes the Ext5 check");
        assert_eq!(verify_opening(&params, &r_p, v_p, &op), Err(BitzError::CorrectionProducts));
        assert_eq!(verify_opening(&params, &r_p, v_p + Ext5::ONE, &op), Err(BitzError::IntegerRound));

        // A lie on R compensated in hat keeps the Ext5 value: hat[5 j + k] += d, R[c] += M[c][k] d.
        let public = Public::new(&params, &r_p);
        let mut lie = honest();
        let (j, k) = (1usize, 2usize);
        lie.hat[COORDS * j + k] = lie.hat[COORDS * j + k].checked_add(U256::from_u128(1)).unwrap();
        for c in 0..COORDS {
            let m = public.m_int[(c * params.l2() + j) * COORDS + k];
            lie.correction[c] = lie.correction[c].checked_add(U256::from_u128(m as u128)).unwrap();
        }
        let (v_p, op) = open_round(&params, &words, &r_p, lie);
        assert_eq!(v_p, true_v, "the compensated mutant passes the Ext5 check");
        assert_eq!(verify_opening(&params, &r_p, v_p, &op), Err(BitzError::HatProducts));

        // Tampered evaluations after the products.
        let (v_p, op) = open_round(&params, &words, &r_p, honest());
        let mut bad = op.clone();
        bad.bitz.bits_eval ^= BinExt::ONE;
        assert_eq!(verify_opening(&params, &r_p, v_p, &bad), Err(BitzError::DataSumcheck));
        let mut bad = op;
        bad.bitz.mask_eval ^= BinExt::ONE;
        assert_eq!(verify_opening(&params, &r_p, v_p, &bad), Err(BitzError::MaskSumcheck));
    }

    /// #tooth: a prover that commits `bits` but runs the bridge on `bits` with one bit flipped
    /// (claiming the flipped table's honest value, so every bridge check passes) is caught by the
    /// data table's opening.
    #[test]
    fn tooth_one_flipped_bit_is_caught_by_the_data_opening() {
        let log_n = 13;
        let params = BitzParams::new(log_n).unwrap();
        let words = random_words(log_n, 3);
        let mut flipped = words.clone();
        flipped[17] ^= 1 << 5;
        let r_p = point(log_n, 3);
        let data_pcs = BinPcsParams::qrom_128(log_n).unwrap();
        let (commitment, state) = pcs::commit(&data_pcs, &words);
        let mut t = BinTranscript::new(OPENING_PROTOCOL);
        t.absorb_digest(b"bitz/data-root", &commitment.root);
        let (v_p, bitz, claim) = prove(&params, &flipped, &r_p, &mut XofRng::from_seed([4; 32]), &mut t).unwrap();
        assert_ne!(v_p, ext5_eval(&params, &words, &r_p));
        let mut tv = BinTranscript::new(OPENING_PROTOCOL);
        tv.absorb_digest(b"bitz/data-root", &commitment.root);
        assert_eq!(verify(&params, &r_p, v_p, &bitz, &mut tv), Ok(claim.clone()), "the bridge itself accepts");
        let opening = pcs::open(&data_pcs, &state, &[claim], &mut t).unwrap();
        let op = BitzOpening { commitment, bitz, opening };
        assert!(matches!(verify_opening(&params, &r_p, v_p, &op), Err(BitzError::Pcs(_))));
    }

    /// The published integers of the masked round are simulatable from `(r_p, v_p)`: real and
    /// simulated rounds agree on every bucket statistic we test, both satisfy the verifier's
    /// `Ext5` check, and the unmasked column sums (published BitZ) are a deterministic function of
    /// the witness that the masked `hat` values do not reveal.
    #[test]
    fn masked_round_is_simulatable() {
        let log_n = 13;
        let params = BitzParams::new(log_n).unwrap();
        let r_p = point(log_n, 5);
        let w0 = vec![0u64; (1 << log_n) / 64];
        let w1 = random_words(log_n, 6);
        let public = Public::new(&params, &r_p);
        let mut rng = XofRng::from_seed([7; 32]);
        let trials = 4000;
        let buckets = |x: &U256, shift: usize| ((x.0[shift / 64] >> (shift % 64)) & 0xF) as usize;
        let mut hist = [[0u32; 16]; 3];
        let mut top = [[0u32; 16]; 3];
        let mut corr_mid = [[0u32; 16]; 3];
        for trial in 0..trials {
            let (hat, corr, v) = match trial % 3 {
                0 => {
                    let r = masked_round(&params, &w0, &r_p, &mut rng);
                    (r.hat, r.correction, ext5_eval(&params, &w0, &r_p))
                }
                1 => {
                    let r = masked_round(&params, &w1, &r_p, &mut rng);
                    (r.hat, r.correction, ext5_eval(&params, &w1, &r_p))
                }
                _ => {
                    let v = ext5_eval(&params, &w1, &r_p);
                    let (h, c) = simulate_masked_round(&params, &r_p, v, &mut rng).expect("nonnegative simulated R");
                    (h, c, v)
                }
            };
            assert_eq!(integer_round_value(&public, &hat, &corr), v);
            assert!(hat.iter().all(|h| h.bits() <= params.kb + 1));
            assert!(corr.iter().all(|r| r.bits() <= params.r_bits));
            hist[trial % 3][buckets(&hat[0], 0)] += 1;
            top[trial % 3][buckets(&hat[0], params.kb - 4)] += 1;
            corr_mid[trial % 3][buckets(&corr[0], 120)] += 1;
        }
        // Two-sample chi-square on 16 buckets (15 dof; 99.9% quantile ~ 37.7).
        let chi = |a: &[u32; 16], b: &[u32; 16]| -> f64 {
            a.iter()
                .zip(b)
                .map(|(&x, &y)| {
                    let (x, y) = (x as f64, y as f64);
                    if x + y == 0.0 { 0.0 } else { (x - y).powi(2) / (x + y) }
                })
                .sum()
        };
        for (a, b) in [(0, 1), (0, 2), (1, 2)] {
            assert!(chi(&hist[a], &hist[b]) < 37.7, "low-bit histograms differ: {:?}", (a, b));
            assert!(chi(&top[a], &top[b]) < 37.7, "top-bit histograms differ: {:?}", (a, b));
            assert!(chi(&corr_mid[a], &corr_mid[b]) < 37.7, "R histograms differ: {:?}", (a, b));
        }
        // Unmasked BitZ publishes `mu`, which separates the two witnesses deterministically.
        let mu0 = column_sums(&params, &public, &w0);
        let mu1 = column_sums(&params, &public, &w1);
        assert!(mu0.iter().all(|&m| m == 0));
        assert!(mu1.iter().any(|&m| m != 0));
    }

    /// Sparse streaming GKR provers (`hat` and `correction`, plain and ZK) match the dense
    /// reference byte-for-byte across multiple memory caps (exercising `t = 0, 1, 2, >= 3`,
    /// streaming rounds, and compact small-layer caches).
    #[test]
    fn sparse_gkr_matches_dense_bit_for_bit() {
        use crate::bitz_gkr::ZkGkrMasks;
        for log_n in [13usize, 14] {
            let params = BitzParams::new(log_n).unwrap();
            let words = random_words(log_n, log_n as u8);
            let r_p = point(log_n, (log_n + 3) as u8);
            let public = Public::new(&params, &r_p);
            let mut rng = XofRng::from_seed([log_n as u8 + 11; 32]);
            let round = masked_round(&params, &words, &r_p, &mut rng);
            let mwords = mask_words(&params, &round.masks, &round.eps);

            // Plain + ZK hat GKR.
            let hat_bv = K_VARS + params.l2_vars;
            let hat_pv = params.l1_vars + 1;
            let hat_out = hat_outputs(&params, &round.hat);
            let dense_hat_leaves = hat_leaves(&params, &public, &words, &mwords);
            let (d_out, d_proof, d_claim) = bitz_gkr::prove(
                dense_hat_leaves.clone(),
                Some(hat_out.clone()),
                hat_bv,
                hat_pv,
                b"bitz/hat-gkr",
                &mut BinTranscript::new(b"eq-hat"),
            );
            let mut m_rng = XofRng::from_seed([55; 32]);
            let hat_masks = ZkGkrMasks::random(hat_bv, hat_pv, || BinExt([(); 5].map(|_| GF2_64(m_rng.next_u64()))));
            let (dz_out, dz_proof, dz_claim) = bitz_gkr::prove_zk(
                dense_hat_leaves,
                Some(hat_out.clone()),
                hat_bv,
                hat_pv,
                &hat_masks,
                b"bitz/hat-gkr",
                &mut BinTranscript::new(b"eq-hat-zk"),
            );

            // Force tiny caps so `m_small` ranges from 2 up to `hat_pv`, exercising all streaming paths.
            for cap in [80usize, 320, 2048, sparse_gkr::DEFAULT_SMALL_ELEMS] {
                let (s_out, s_proof, s_claim) = sparse_gkr::prove_hat_gkr_plain_with_cap(
                    &params,
                    &public,
                    &words,
                    &mwords,
                    hat_out.clone(),
                    cap,
                    &mut BinTranscript::new(b"eq-hat"),
                );
                assert_eq!((s_out, s_proof, s_claim), (d_out.clone(), d_proof.clone(), d_claim.clone()), "plain hat log_n={log_n} cap={cap}");

                let (sz_out, sz_proof, sz_claim) = sparse_gkr::prove_hat_gkr_zk_with_cap(
                    &params,
                    &public,
                    &words,
                    &mwords,
                    hat_out.clone(),
                    &hat_masks,
                    cap,
                    &mut BinTranscript::new(b"eq-hat-zk"),
                );
                assert_eq!((sz_out, sz_proof, sz_claim), (dz_out.clone(), dz_proof.clone(), dz_claim.clone()), "zk hat log_n={log_n} cap={cap}");
            }

            // Plain + ZK correction GKR.
            let mvars = params.mask_vars();
            let bases = public.correction_bases(&params);
            let g_m = sparse_gkr::corr_base_roots(&public);
            let sigma_gp = sigma_powers(g_pow_u64(P), 1 << T_VARS);
            let corr_out = correction_outputs(&round.correction);
            let dense_corr_leaves = correction_leaves(&params, &bases, &sigma_gp, &mwords);
            let (dc_out, dc_proof, dc_claim) = bitz_gkr::prove(
                dense_corr_leaves.clone(),
                Some(corr_out.clone()),
                K_VARS,
                mvars,
                b"bitz/correction-gkr",
                &mut BinTranscript::new(b"eq-corr"),
            );
            let corr_masks = ZkGkrMasks::random(K_VARS, mvars, || BinExt([(); 5].map(|_| GF2_64(m_rng.next_u64()))));
            let (dcz_out, dcz_proof, dcz_claim) = bitz_gkr::prove_zk(
                dense_corr_leaves,
                Some(corr_out.clone()),
                K_VARS,
                mvars,
                &corr_masks,
                b"bitz/correction-gkr",
                &mut BinTranscript::new(b"eq-corr-zk"),
            );

            for cap in [128usize, 4096, 65536, sparse_gkr::DEFAULT_SMALL_ELEMS] {
                let (sc_out, sc_proof, sc_claim) = sparse_gkr::prove_corr_gkr_plain_with_cap(
                    &params,
                    &g_m,
                    &sigma_gp,
                    &mwords,
                    corr_out.clone(),
                    cap,
                    &mut BinTranscript::new(b"eq-corr"),
                );
                assert_eq!((sc_out, sc_proof, sc_claim), (dc_out.clone(), dc_proof.clone(), dc_claim.clone()), "plain corr log_n={log_n} cap={cap}");

                let (scz_out, scz_proof, scz_claim) = sparse_gkr::prove_corr_gkr_zk_with_cap(
                    &params,
                    &g_m,
                    &sigma_gp,
                    &mwords,
                    corr_out.clone(),
                    &corr_masks,
                    cap,
                    &mut BinTranscript::new(b"eq-corr-zk"),
                );
                assert_eq!((scz_out, scz_proof, scz_claim), (dcz_out.clone(), dcz_proof.clone(), dcz_claim.clone()), "zk corr log_n={log_n} cap={cap}");
            }
        }
    }

    /// Measure `BitzBridge` prove/verify speed and peak RSS at `log_n = 23` (1 MiB of bits).
    /// Run with `cargo test --release -p dsig-ring-switch --lib bitz_bridge::tests::bitz_bridge_log23_rss -- --ignored --nocapture`.
    #[test]
    #[ignore = "large log_n = 23 RSS benchmark"]
    fn bitz_bridge_log23_rss() {
        let log_n = 23;
        let params = BitzParams::new(log_n).unwrap();
        let words = random_words(log_n, 42);
        let r_p = point(log_n, 43);
        let mut rng = XofRng::from_seed([44; 32]);
        let mut tp = BinTranscript::new(b"rss-bench");
        let t0 = std::time::Instant::now();
        let (v_p, proof, claim) = prove(&params, &words, &r_p, &mut rng, &mut tp).unwrap();
        let prove_time = t0.elapsed();
        let t1 = std::time::Instant::now();
        let mut tv = BinTranscript::new(b"rss-bench");
        let vclaim = verify(&params, &r_p, v_p, &proof, &mut tv).unwrap();
        let verify_time = t1.elapsed();
        assert_eq!(vclaim, claim);
        assert_eq!(v_p, ext5_eval(&params, &words, &r_p));
        println!(
            "BitzBridge log_n=23: proof={} B, prove={prove_time:?}, verify={verify_time:?}",
            proof_bytes(&proof)
        );
    }
}
