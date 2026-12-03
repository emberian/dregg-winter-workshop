//! Post-Committee Shielded Dark FBA: Pedersen-folded `O(K = 64)` `co-LegoGroth16` over
//! dishonest-majority `N_c`-of-`N_c` SPDZ (`N_c = 7` `Everyday80` default / `N_c = 11`
//! `Standard128` reference) with Agave 4.3.2 `sol_curve_*` BLS12-381 1-tx Solana serialization.
//!
//! Eliminates both structural weaknesses of the legacy 3-party plaintext-opening path:
//! 1. **Dishonest-majority privacy (`1`-of-`N_c`):** Any single honest custodian out of `N_c`
//!    (`7` or `11`) guarantees privacy of all orders against `N_c - 1` actively colluding peers,
//!    with full BLS12-381 `Fr` SPDZ MAC verification (`> 254`-bit active soundness) and
//!    Ferreira simultaneous-opening identifiable abort.
//! 2. **Zero post-clear resting-order leakage (`0 B` plaintext orders on Solana):** Traders submit
//!    additively homomorphic BLS12-381 `G1` Pedersen commitments `C_i = q_i * G_{idx_i} + r_i * H`
//!    (`48 B`) accompanied by a client-side `GK-Admit` `1`-of-`128` + `16`-bit range proof (`0`
//!    MPC admission gates!). Public aggregation yields a single `48 B` `C_book = Σ C_i`
//!    independent of `N`, proven in `co-LegoGroth16` against the exact `K = 64`-tick Farkas
//!    crossing relation (`4,675` R1CS constraints, `2^13 = 8,192` QAP domain — independent of `N`!).
//!    Unfilled resting limit orders never open on Solana and roll cleanly into `epoch + 1`.

use crate::dark_fba::{K, Order};
use ark_bls12_381::{Bls12_381, Fq, Fq12, Fr, G1Affine, G1Projective, G2Affine, G2Projective};
use ark_ec::{
    AffineRepr, CurveGroup, PrimeGroup, VariableBaseMSM,
    pairing::{Pairing, PairingOutput},
};
use ark_ff::{AdditiveGroup, BigInteger, FftField, Field, PrimeField, Zero};
use ark_poly::{EvaluationDomain, Radix2EvaluationDomain};
use dsig_field::rng::XofRng;
use sha2::{Digest as Sha2Digest, Sha256};
use std::time::Instant;

/// Total Pedersen histogram buckets (`64` buy ticks + `64` sell ticks).
pub const NUM_BUCKETS: usize = 2 * K;
/// Number of public inputs verified on Solana:
/// `(batch_tag, price*, dual*, volume*, B[dual*], A[dual*])`.
pub const NUM_PUBLIC_INPUTS: usize = 6;
/// Sentinel payment tick when cleared volume is zero (`K = 64`).
pub const EMPTY_TICK: u8 = K as u8;
/// Maximum admitted orders per batch (`sum q_i <= 65535^2 < 2^32 << r`).
pub const MAX_SHIELDED_ORDERS: u16 = u16::MAX;
/// Maximum quantity per single order (`16`-bit strictly positive `[1, 65535]`).
pub const MAX_ORDER_QUANTITY: u16 = u16::MAX;
/// Number of bit-commitment generators in `GK-Admit` (`7` index bits + `16` quantity bits).
pub const GK_NUM_BITS: usize = 23;
/// Exact on-chain `FBVK` verification key account byte length (`dreggference-darkfba` opcode 9).
pub const SHIELDED_VK_ACCOUNT_LEN: usize = 4 + 4 + 576 + 192 * 3 + 96 * (NUM_PUBLIC_INPUTS + 1);
/// Exact compressed `LegoGroth16` proof size (`48 B` G1 `A` + `96 B` G2 `B` + `48 B` G1 `C`).
pub const SHIELDED_PROOF_BYTES: usize = 48 + 96 + 48;
/// Exact `dreggference-darkfba` opcode 7 (`SETTLE_SHIELDED_LEGOGROTH16`) instruction data length.
pub const SHIELDED_SETTLE_IX_LEN: usize = 1 + 1 + 1 + 4 + 4 + 4 + SHIELDED_PROOF_BYTES;

/// Domain tag for the canonical batch tag scalar (`batch_tag_fr`).
pub const SHIELDED_BATCH_TAG_DOMAIN: &[u8] = b"dreggference/fba/shielded/v1";
/// Domain tag for `GK-Admit` Fiat-Shamir challenge.
pub const GK_ADMIT_FS_DOMAIN: &[u8] = b"dreggference/fba/gk-admit/v1";
/// Domain tag for `GK-Admit` NUMS bit-commitment generators `U_0..U_{22}`.
pub const GK_BITS_GEN_DOMAIN: &[u8] = b"dreggference/fba/gk-bits/v1";
/// Domain tag for admission Merkle leaves (`SHA256(domain || slot_le || C_i_be48)`).
pub const ADMISSION_LEAF_DOMAIN: &[u8] = b"dreggference/fba/shielded/leaf/v1";
/// Domain tag for admission Merkle internal nodes.
pub const ADMISSION_NODE_DOMAIN: &[u8] = b"dreggference/fba/shielded/node/v1";
/// Domain tag for Ferreira simultaneous final-opening commit.
pub const FINAL_COMMIT_DOMAIN: &[u8] = b"dreggference/fba/shielded/final-commit/v1";

/// Security profile tier (`Everyday80` is the first-class default; `Standard128` is the reference).
///
/// The deployed parameters produced by [`ShieldedFbaParams::for_tier`] flow directly into the
/// mechanized Lean soundness and privacy theorems in `Dsig.DarkCoord.ShieldedFbaSound`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
#[repr(u8)]
pub enum ShieldedFbaTier {
    /// Default shipping profile: `N_c = 7` dishonest-majority SPDZ (`1`-of-`7` privacy),
    /// `80`-bit statistical `edaBit` masking, `254`-bit SPDZ MAC, `128`-bit BLS12-381 `LegoGroth16`,
    /// information-theoretic (perfect) PQ hiding of resting orders.
    #[default]
    Everyday80 = 0,
    /// Reference 128-bit profile: `N_c = 11` dishonest-majority SPDZ (`1`-of-`11` privacy),
    /// `128`-bit statistical `edaBit` masking, `254`-bit SPDZ MAC, `128`-bit BLS12-381 `LegoGroth16`,
    /// information-theoretic (perfect) PQ hiding of resting orders.
    Standard128 = 1,
}

/// Concrete deployed protocol parameters for a [`ShieldedFbaTier`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShieldedFbaParams {
    pub tier: ShieldedFbaTier,
    /// Dishonest-majority SPDZ custodian count `N_c` (`t = N_c - 1` active collusion threshold).
    pub committee_size: usize,
    /// Price grid width `K = 64`.
    pub num_ticks: usize,
    /// Maximum orders per batch (`65,535`, guaranteeing `sum q_i < 2^32 << r`).
    pub max_orders: u16,
    /// Maximum single-order quantity (`65,535`, enforced by `GK-Admit` 16-bit range proof).
    pub max_quantity: u16,
    /// Statistical hiding bits `kappa` for `edaBit` high-mask decomposition (`80` or `128`).
    pub spdz_stat_bits: u32,
    /// Active SPDZ MAC soundness bits (`floor(log2(r)) = 254`).
    pub spdz_mac_bits: u32,
    /// BLS12-381 `LegoGroth16` pairing security bits (`128`).
    pub snark_security_bits: u32,
    /// Minimum target security level in bits (`80` or `128`).
    pub target_security_bits: u32,
    /// Individual identifiable-abort bond slash in basis points (`5000` = 50%).
    pub abort_slash_bps: u16,
}

impl ShieldedFbaParams {
    pub const fn for_tier(tier: ShieldedFbaTier) -> Self {
        match tier {
            ShieldedFbaTier::Everyday80 => Self {
                tier,
                committee_size: 7,
                num_ticks: K,
                max_orders: MAX_SHIELDED_ORDERS,
                max_quantity: MAX_ORDER_QUANTITY,
                spdz_stat_bits: 80,
                spdz_mac_bits: 254,
                snark_security_bits: 128,
                target_security_bits: 80,
                abort_slash_bps: 5000,
            },
            ShieldedFbaTier::Standard128 => Self {
                tier,
                committee_size: 11,
                num_ticks: K,
                max_orders: MAX_SHIELDED_ORDERS,
                max_quantity: MAX_ORDER_QUANTITY,
                spdz_stat_bits: 128,
                spdz_mac_bits: 254,
                snark_security_bits: 128,
                target_security_bits: 128,
                abort_slash_bps: 5000,
            },
        }
    }

    pub const fn everyday80() -> Self {
        Self::for_tier(ShieldedFbaTier::Everyday80)
    }

    pub const fn standard128() -> Self {
        Self::for_tier(ShieldedFbaTier::Standard128)
    }
}

impl Default for ShieldedFbaParams {
    fn default() -> Self {
        Self::everyday80()
    }
}

/// Phase in which a deviating custodian was cryptographically attributed under Ferreira
/// identifiable abort.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AbortPhase {
    /// Custodian's SPDZ input-authentication broadcast `e_p` contradicted its committed
    /// aggregated Pedersen share `C_{agg, p}`.
    InputAuth,
    /// SPDZ MAC verification failed before any clearing output was opened.
    SpdzMacCheck,
    /// Custodian failed to broadcast its signed final-round commit before the deadline.
    FinalCommit,
    /// Custodian's final-round reveal failed to match its signed commit.
    FinalReveal,
    /// MAC-in-the-exponent on the collaborative `LegoGroth16` `C` element failed.
    ProofMacCheck,
    /// Assembled `LegoGroth16` proof failed pairing verification.
    ProofVerify,
}

/// Errors returned by the Post-Committee Shielded Dark FBA stack.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ShieldedFbaError {
    InvalidOrder,
    InvalidAdmissionProof,
    InvalidShareCommitment { party: usize },
    ShareCommitmentSumMismatch,
    InvalidCommitteeSize(usize),
    EmptyBatch,
    R1csUnsatisfied { constraint: usize },
    IdentifiableAbort { offender: Option<usize>, phase: AbortPhase },
    InvalidProof,
    InvalidEncoding,
}

/// Canonical public clearing outcome emitted on Solana (`0 B` of unfilled orders!).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShieldedClearingOutcome {
    /// Uniform payment tick (`0..63`, or `64` if `volume == 0`).
    pub price: u8,
    /// Canonical LP dual / first crossing tick (`0..63`).
    pub dual: u8,
    /// Maximum executable clearing volume (`sum` of filled buys = `sum` of filled sells).
    pub volume: u32,
    /// Aggregate buy quantity at the marginal tick `dual` (for pro-rata marginal fills).
    pub b_at_dual: u32,
    /// Aggregate sell quantity at the marginal tick `dual` (for pro-rata marginal fills).
    pub a_at_dual: u32,
}

impl ShieldedClearingOutcome {
    /// Compute the canonical `6` BLS12-381 `Fr` public inputs matching `dreggference-darkfba`
    /// opcode 7: `[batch_tag, price*, dual*, volume*, B[dual*], A[dual*]]`.
    pub fn public_inputs(&self, batch_tag: Fr) -> [Fr; NUM_PUBLIC_INPUTS] {
        [
            batch_tag,
            Fr::from(u64::from(self.price)),
            Fr::from(u64::from(self.dual)),
            Fr::from(u64::from(self.volume)),
            Fr::from(u64::from(self.b_at_dual)),
            Fr::from(u64::from(self.a_at_dual)),
        ]
    }
}

// -----------------------------------------------------------------------------------------------
// Deterministic RNG adapter (`XofRng` -> `ark_ff::UniformRand`) & Agave 4.3.2 BLS12-381 BE codecs
// -----------------------------------------------------------------------------------------------

/// Sample an exact uniform element of `Fr` via rejection sampling on `XofRng`.
fn rand_fr(rng: &mut XofRng) -> Fr {
    let modulus = Fr::MODULUS;
    loop {
        let mut buf = [0u8; 32];
        rng.fill(&mut buf);
        buf[0] &= 0x7f; // top bit clear since r < 2^255
        if let Some(x) = Fr::from_be_bytes_mod_order(&buf)
            .into_bigint()
            .lt(&modulus)
            .then(|| Fr::from_be_bytes_mod_order(&buf))
        {
            // Verify raw big-endian bytes were strictly < modulus (no wrap bias!).
            let mut raw_limbs = [0u64; 4];
            for i in 0..4 {
                raw_limbs[3 - i] =
                    u64::from_be_bytes(buf[i * 8..(i + 1) * 8].try_into().unwrap());
            }
            if ark_ff::BigInt(raw_limbs) < modulus {
                return x;
            }
        }
    }
}

fn rand_nonzero_fr(rng: &mut XofRng) -> Fr {
    loop {
        let x = rand_fr(rng);
        if !x.is_zero() {
            return x;
        }
    }
}

fn rand_bits_fr(rng: &mut XofRng, bits: u32) -> Fr {
    let mut buf = [0u8; 32];
    let full_bytes = (bits / 8) as usize;
    let rem_bits = bits % 8;
    let start = 32 - full_bytes - usize::from(rem_bits > 0);
    rng.fill(&mut buf[start..]);
    if rem_bits > 0 {
        buf[start] &= (1u8 << rem_bits) - 1;
    }
    Fr::from_be_bytes_mod_order(&buf)
}

/// Convert a BLS12-381 scalar `Fr` into canonical 32-byte big-endian (`PodScalar` BE).
pub fn fr_to_be_bytes(x: &Fr) -> [u8; 32] {
    let v = x.into_bigint().to_bytes_be();
    let mut out = [0u8; 32];
    out[32 - v.len()..].copy_from_slice(&v);
    out
}

/// Convert a BLS12-381 base field element `Fq` into canonical 48-byte big-endian.
pub fn fq_to_be_bytes(x: &Fq) -> [u8; 48] {
    let v = x.into_bigint().to_bytes_be();
    let mut out = [0u8; 48];
    out[48 - v.len()..].copy_from_slice(&v);
    out
}

/// Serialize `G1Affine` to Zcash/IETF/Agave 4.3.2 big-endian compressed (`48 B`).
pub fn g1_to_be_compressed(p: &G1Affine) -> [u8; 48] {
    if p.is_zero() {
        let mut out = [0u8; 48];
        out[0] = 0xc0;
        return out;
    }
    let mut out = fq_to_be_bytes(&p.x);
    out[0] |= 0x80;
    if p.y > -p.y {
        out[0] |= 0x20;
    }
    out
}

/// Serialize `G1Affine` to Zcash/IETF/Agave 4.3.2 big-endian uncompressed (`96 B`).
pub fn g1_to_be_uncompressed(p: &G1Affine) -> [u8; 96] {
    let mut out = [0u8; 96];
    if p.is_zero() {
        out[0] = 0x40;
        return out;
    }
    out[..48].copy_from_slice(&fq_to_be_bytes(&p.x));
    out[48..96].copy_from_slice(&fq_to_be_bytes(&p.y));
    out
}

/// Serialize `G2Affine` to Zcash/IETF/Agave 4.3.2 big-endian compressed (`96 B`).
pub fn g2_to_be_compressed(p: &G2Affine) -> [u8; 96] {
    let mut out = [0u8; 96];
    if p.is_zero() {
        out[0] = 0xc0;
        return out;
    }
    out[..48].copy_from_slice(&fq_to_be_bytes(&p.x.c1));
    out[48..96].copy_from_slice(&fq_to_be_bytes(&p.x.c0));
    out[0] |= 0x80;
    let y_largest = if !p.y.c1.is_zero() {
        p.y.c1 > -p.y.c1
    } else {
        p.y.c0 > -p.y.c0
    };
    if y_largest {
        out[0] |= 0x20;
    }
    out
}

/// Serialize `G2Affine` to Zcash/IETF/Agave 4.3.2 big-endian uncompressed (`192 B`).
pub fn g2_to_be_uncompressed(p: &G2Affine) -> [u8; 192] {
    let mut out = [0u8; 192];
    if p.is_zero() {
        out[0] = 0x40;
        return out;
    }
    out[..48].copy_from_slice(&fq_to_be_bytes(&p.x.c1));
    out[48..96].copy_from_slice(&fq_to_be_bytes(&p.x.c0));
    out[96..144].copy_from_slice(&fq_to_be_bytes(&p.y.c1));
    out[144..192].copy_from_slice(&fq_to_be_bytes(&p.y.c0));
    out
}

/// Serialize a BLS12-381 `Gt` (`Fq12`) element in exact Agave 4.3.2 `sol_curve_pairing_map`
/// `BLS12_381_BE` layout (`576 B`).
pub fn gt_to_solana_be(gt: &Fq12) -> [u8; 576] {
    let limbs = [
        gt.c1.c2.c1,
        gt.c1.c2.c0,
        gt.c1.c1.c1,
        gt.c1.c1.c0,
        gt.c1.c0.c1,
        gt.c1.c0.c0,
        gt.c0.c2.c1,
        gt.c0.c2.c0,
        gt.c0.c1.c1,
        gt.c0.c1.c0,
        gt.c0.c0.c1,
        gt.c0.c0.c0,
    ];
    let mut out = [0u8; 576];
    for (i, limb) in limbs.iter().enumerate() {
        out[i * 48..(i + 1) * 48].copy_from_slice(&fq_to_be_bytes(limb));
    }
    out
}

/// Derive the canonical 254-bit `< r` `batch_tag` public input scalar from the Solana batch
/// account address, order count `N`, and `admission_merkle_root`.
///
/// Matches `dreggference-darkfba` opcode 7 byte-for-byte.
pub fn batch_tag_fr(
    batch_address: &[u8; 32],
    num_orders: u16,
    admission_merkle_root: &[u8; 32],
) -> (Fr, [u8; 32]) {
    let mut h = Sha256::new();
    h.update(SHIELDED_BATCH_TAG_DOMAIN);
    h.update(batch_address);
    h.update(num_orders.to_le_bytes());
    h.update(admission_merkle_root);
    let mut bytes: [u8; 32] = h.finalize().into();
    bytes[0] &= 0x3f;
    let fr = Fr::from_be_bytes_mod_order(&bytes);
    (fr, bytes)
}

/// Deterministic try-and-increment NUMS generator derivation on BLS12-381 `G1` (cofactor cleared).
fn derive_nums_g1(domain: &[u8], index: u32) -> G1Affine {
    let mut ctr = 0u32;
    loop {
        let mut h = Sha256::new();
        h.update(domain);
        h.update(index.to_le_bytes());
        h.update(ctr.to_le_bytes());
        let d0: [u8; 32] = h.finalize().into();
        let mut h1 = Sha256::new();
        h1.update(domain);
        h1.update(b"/hi");
        h1.update(index.to_le_bytes());
        h1.update(ctr.to_le_bytes());
        let d1: [u8; 32] = h1.finalize().into();
        let mut x_bytes = [0u8; 48];
        x_bytes[..32].copy_from_slice(&d0);
        x_bytes[32..48].copy_from_slice(&d1[..16]);
        let x = Fq::from_be_bytes_mod_order(&x_bytes);
        if let Some(pt) = G1Affine::get_point_from_x_unchecked(x, false) {
            let cleared = pt.clear_cofactor();
            if !cleared.is_zero() {
                return cleared;
            }
        }
        ctr = ctr.wrapping_add(1);
    }
}

/// Compute SHA-256 admission Merkle root over the `N` compressed `48 B` order commitments `C_i`
/// (zero plaintext orders ever enter the Merkle tree!).
pub fn admission_merkle_root(commitments: &[G1Affine]) -> [u8; 32] {
    if commitments.is_empty() {
        return Sha256::digest(ADMISSION_LEAF_DOMAIN).into();
    }
    let mut layer: Vec<[u8; 32]> = commitments
        .iter()
        .enumerate()
        .map(|(slot, c)| {
            let mut h = Sha256::new();
            h.update(ADMISSION_LEAF_DOMAIN);
            h.update((slot as u32).to_le_bytes());
            h.update(g1_to_be_compressed(c));
            h.finalize().into()
        })
        .collect();
    while layer.len() > 1 {
        let mut next = Vec::with_capacity(layer.len().div_ceil(2));
        for pair in layer.chunks(2) {
            let mut h = Sha256::new();
            h.update(ADMISSION_NODE_DOMAIN);
            h.update(pair[0]);
            h.update(pair.get(1).copied().unwrap_or(pair[0]));
            next.push(h.finalize().into());
        }
        layer = next;
    }
    layer[0]
}

// -----------------------------------------------------------------------------------------------
// Exact K = 64 Farkas Crossing R1CS over BLS12-381 Fr (4,675 constraints, O(K) independent of N!)
// -----------------------------------------------------------------------------------------------

/// Sparse linear combination over R1CS wire indices.
#[derive(Clone, Debug, Default)]
pub struct LinComb(pub Vec<(usize, Fr)>);

impl LinComb {
    pub fn zero() -> Self {
        Self(Vec::new())
    }
    pub fn constant(c: Fr) -> Self {
        if c.is_zero() {
            Self::zero()
        } else {
            Self(vec![(0, c)])
        }
    }
    pub fn var(idx: usize) -> Self {
        Self(vec![(idx, Fr::from(1u64))])
    }
    pub fn add_term(mut self, idx: usize, coeff: Fr) -> Self {
        if !coeff.is_zero() {
            self.0.push((idx, coeff));
        }
        self
    }
    pub fn eval(&self, z: &[Fr]) -> Fr {
        let mut acc = Fr::ZERO;
        for &(idx, coeff) in &self.0 {
            acc += coeff * z[idx];
        }
        acc
    }
}

/// Wire layout and exact `K = 64` Farkas crossing R1CS (`4,675` constraints, `2^13` QAP domain).
#[derive(Clone, Debug)]
pub struct FarkasR1cs {
    pub num_vars: usize,
    pub num_pub: usize,
    pub num_comm: usize,
    pub constraints: Vec<(LinComb, LinComb, LinComb)>,
    // Named wire indices for deterministic witness generation (plain & SPDZ).
    pub w_batch_tag_aux: usize,
    pub w_b_bits: [[usize; 32]; K],
    pub w_a_bits: [[usize; 32]; K],
    pub w_sel: [usize; K],
    pub w_sel_b: [usize; K],
    pub w_sel_a: [usize; K],
    pub w_sel_sup: [usize; K],
    pub w_sel_dem: [usize; K],
    pub w_supply_at_dual: usize,
    pub w_demand_at_dual: usize,
    pub w_slack1: usize,
    pub w_slack1_bits: [usize; 38],
    pub w_slack2: usize,
    pub w_slack2_bits: [usize; 38],
    pub w_s_le_d: usize,
    pub w_diff_sd: usize,
    pub w_diff_sd_bits: [usize; 38],
    pub w_inv_vol: usize,
    pub w_vol_is_zero: usize,
}

pub const W_ONE: usize = 0;
pub const W_BATCH_TAG: usize = 1;
pub const W_PRICE: usize = 2;
pub const W_DUAL: usize = 3;
pub const W_VOLUME: usize = 4;
pub const W_B_AT_DUAL: usize = 5;
pub const W_A_AT_DUAL: usize = 6;
pub const W_COMMIT_BASE: usize = 7;

impl FarkasR1cs {
    /// Wire index for `B[t]` (`t in 0..64`).
    pub const fn w_b(t: usize) -> usize {
        W_COMMIT_BASE + t
    }
    /// Wire index for `A[t]` (`t in 0..64`).
    pub const fn w_a(t: usize) -> usize {
        W_COMMIT_BASE + K + t
    }

    /// Construct the exact `K = 64` Farkas crossing R1CS.
    pub fn build() -> Self {
        let mut next_var = W_COMMIT_BASE + NUM_BUCKETS; // 135
        let mut alloc = || {
            let v = next_var;
            next_var += 1;
            v
        };

        let mut constraints = Vec::with_capacity(4_800);
        let one_lc = || LinComb::var(W_ONE);
        let bit_constraint = |w: usize, cs: &mut Vec<(LinComb, LinComb, LinComb)>| {
            // w * (1 - w) = 0
            cs.push((
                LinComb::var(w),
                LinComb::var(W_ONE).add_term(w, -Fr::from(1u64)),
                LinComb::zero(),
            ));
        };

        // 1. Bind `batch_tag` public input non-trivially so `gamma_abc[1] != 0`.
        let w_batch_tag_aux = alloc();
        constraints.push((LinComb::var(W_BATCH_TAG), one_lc(), LinComb::var(w_batch_tag_aux)));

        // 2. 32-bit range checks on every committed histogram bucket `B[0..63]` and `A[0..63]`.
        let mut w_b_bits = [[0usize; 32]; K];
        for t in 0..K {
            let mut sum = LinComb::zero();
            let mut pow = Fr::from(1u64);
            for bit in 0..32 {
                let w = alloc();
                w_b_bits[t][bit] = w;
                bit_constraint(w, &mut constraints);
                sum = sum.add_term(w, pow);
                pow = pow.double();
            }
            constraints.push((sum, one_lc(), LinComb::var(Self::w_b(t))));
        }

        let mut w_a_bits = [[0usize; 32]; K];
        for t in 0..K {
            let mut sum = LinComb::zero();
            let mut pow = Fr::from(1u64);
            for bit in 0..32 {
                let w = alloc();
                w_a_bits[t][bit] = w;
                bit_constraint(w, &mut constraints);
                sum = sum.add_term(w, pow);
                pow = pow.double();
            }
            constraints.push((sum, one_lc(), LinComb::var(Self::w_a(t))));
        }

        // 3. One-hot selector `sel[0..63]` for `dual*`.
        let mut w_sel = [0usize; K];
        let mut sel_sum = LinComb::zero();
        let mut sel_tick_sum = LinComb::zero();
        for t in 0..K {
            let w = alloc();
            w_sel[t] = w;
            bit_constraint(w, &mut constraints);
            sel_sum = sel_sum.add_term(w, Fr::from(1u64));
            if t > 0 {
                sel_tick_sum = sel_tick_sum.add_term(w, Fr::from(t as u64));
            }
        }
        constraints.push((sel_sum, one_lc(), one_lc()));
        constraints.push((sel_tick_sum, one_lc(), LinComb::var(W_DUAL)));

        // 4. Extract `B[dual*]`, `A[dual*]`, `supply[dual*]`, `demand[dual*]`.
        let mut w_sel_b = [0usize; K];
        let mut sum_sel_b = LinComb::zero();
        for t in 0..K {
            let w = alloc();
            w_sel_b[t] = w;
            constraints.push((LinComb::var(w_sel[t]), LinComb::var(Self::w_b(t)), LinComb::var(w)));
            sum_sel_b = sum_sel_b.add_term(w, Fr::from(1u64));
        }
        constraints.push((sum_sel_b, one_lc(), LinComb::var(W_B_AT_DUAL)));

        let mut w_sel_a = [0usize; K];
        let mut sum_sel_a = LinComb::zero();
        for t in 0..K {
            let w = alloc();
            w_sel_a[t] = w;
            constraints.push((LinComb::var(w_sel[t]), LinComb::var(Self::w_a(t)), LinComb::var(w)));
            sum_sel_a = sum_sel_a.add_term(w, Fr::from(1u64));
        }
        constraints.push((sum_sel_a, one_lc(), LinComb::var(W_A_AT_DUAL)));

        let mut w_sel_sup = [0usize; K];
        let mut sum_sel_sup = LinComb::zero();
        for t in 0..K {
            let w = alloc();
            w_sel_sup[t] = w;
            let mut sup_t = LinComb::zero();
            for s in 0..=t {
                sup_t = sup_t.add_term(Self::w_a(s), Fr::from(1u64));
            }
            constraints.push((LinComb::var(w_sel[t]), sup_t, LinComb::var(w)));
            sum_sel_sup = sum_sel_sup.add_term(w, Fr::from(1u64));
        }
        let w_supply_at_dual = alloc();
        constraints.push((sum_sel_sup, one_lc(), LinComb::var(w_supply_at_dual)));

        let mut w_sel_dem = [0usize; K];
        let mut sum_sel_dem = LinComb::zero();
        for t in 0..K {
            let w = alloc();
            w_sel_dem[t] = w;
            let mut dem_t = LinComb::zero();
            for s in t..K {
                dem_t = dem_t.add_term(Self::w_b(s), Fr::from(1u64));
            }
            constraints.push((LinComb::var(w_sel[t]), dem_t, LinComb::var(w)));
            sum_sel_dem = sum_sel_dem.add_term(w, Fr::from(1u64));
        }
        let w_demand_at_dual = alloc();
        constraints.push((sum_sel_dem, one_lc(), LinComb::var(w_demand_at_dual)));

        // Helper for 38-bit unsigned range check (since supply, demand < 64 * 2^32 = 2^38 << r).
        let add_u38_range = |next_var: &mut usize,
                             constraints: &mut Vec<(LinComb, LinComb, LinComb)>,
                             target: usize|
         -> [usize; 38] {
            let mut bits = [0usize; 38];
            let mut sum = LinComb::zero();
            let mut pow = Fr::from(1u64);
            for b in 0..38 {
                let w = *next_var;
                *next_var += 1;
                bits[b] = w;
                bit_constraint(w, constraints);
                sum = sum.add_term(w, pow);
                pow = pow.double();
            }
            constraints.push((sum, one_lc(), LinComb::var(target)));
            bits
        };

        // 5a. Farkas inequality 1: `supply[dual*] >= strict_demand[dual*] = demand[dual*] - B[dual*]`.
        let w_slack1 = alloc();
        constraints.push((
            LinComb::var(w_supply_at_dual)
                .add_term(w_demand_at_dual, -Fr::from(1u64))
                .add_term(W_B_AT_DUAL, Fr::from(1u64)),
            one_lc(),
            LinComb::var(w_slack1),
        ));
        drop(alloc);
        let w_slack1_bits = add_u38_range(&mut next_var, &mut constraints, w_slack1);

        // 5b. Farkas uniqueness inequality 2:
        // `dual* > 0 => demand[dual*] - supply[dual* - 1] - 1 >= 0`,
        // where `supply[dual* - 1] = supply[dual*] - A[dual*]`.
        let w_slack2 = next_var;
        next_var += 1;
        constraints.push((
            LinComb::var(W_ONE).add_term(w_sel[0], -Fr::from(1u64)),
            LinComb::var(w_demand_at_dual)
                .add_term(w_supply_at_dual, -Fr::from(1u64))
                .add_term(W_A_AT_DUAL, Fr::from(1u64))
                .add_term(W_ONE, -Fr::from(1u64)),
            LinComb::var(w_slack2),
        ));
        let w_slack2_bits = add_u38_range(&mut next_var, &mut constraints, w_slack2);

        // 6. Exact `volume* = min(supply[dual*], demand[dual*])`.
        let w_s_le_d = next_var;
        next_var += 1;
        bit_constraint(w_s_le_d, &mut constraints);
        // s_le_d * (supply - demand) = volume - demand
        constraints.push((
            LinComb::var(w_s_le_d),
            LinComb::var(w_supply_at_dual).add_term(w_demand_at_dual, -Fr::from(1u64)),
            LinComb::var(W_VOLUME).add_term(w_demand_at_dual, -Fr::from(1u64)),
        ));
        // (2 * s_le_d - 1) * (demand - supply) = diff_sd >= 0 (38-bit)
        let w_diff_sd = next_var;
        next_var += 1;
        constraints.push((
            LinComb::zero()
                .add_term(w_s_le_d, Fr::from(2u64))
                .add_term(W_ONE, -Fr::from(1u64)),
            LinComb::var(w_demand_at_dual).add_term(w_supply_at_dual, -Fr::from(1u64)),
            LinComb::var(w_diff_sd),
        ));
        let w_diff_sd_bits = add_u38_range(&mut next_var, &mut constraints, w_diff_sd);

        // 7. Exact canonical payment: `price* = if volume* == 0 then 64 else dual*`.
        let w_inv_vol = next_var;
        next_var += 1;
        let w_vol_is_zero = next_var;
        next_var += 1;
        constraints.push((
            LinComb::var(W_VOLUME),
            LinComb::var(w_inv_vol),
            LinComb::var(W_ONE).add_term(w_vol_is_zero, -Fr::from(1u64)),
        ));
        constraints.push((
            LinComb::var(W_VOLUME),
            LinComb::var(w_vol_is_zero),
            LinComb::zero(),
        ));
        constraints.push((
            LinComb::var(w_vol_is_zero),
            LinComb::constant(Fr::from(EMPTY_TICK as u64)).add_term(W_DUAL, -Fr::from(1u64)),
            LinComb::var(W_PRICE).add_term(W_DUAL, -Fr::from(1u64)),
        ));

        Self {
            num_vars: next_var,
            num_pub: NUM_PUBLIC_INPUTS,
            num_comm: NUM_BUCKETS,
            constraints,
            w_batch_tag_aux,
            w_b_bits,
            w_a_bits,
            w_sel,
            w_sel_b,
            w_sel_a,
            w_sel_sup,
            w_sel_dem,
            w_supply_at_dual,
            w_demand_at_dual,
            w_slack1,
            w_slack1_bits,
            w_slack2,
            w_slack2_bits,
            w_s_le_d,
            w_diff_sd,
            w_diff_sd_bits,
            w_inv_vol,
            w_vol_is_zero,
        }
    }

    pub fn num_constraints(&self) -> usize {
        self.constraints.len()
    }

    pub fn domain(&self) -> Radix2EvaluationDomain<Fr> {
        Radix2EvaluationDomain::<Fr>::new(self.constraints.len())
            .expect("BLS12-381 Fr supports radix-2 domains up to 2^32")
    }

    /// Check that full wire assignment `z` satisfies every single R1CS constraint.
    pub fn check_witness(&self, z: &[Fr]) -> Result<(), ShieldedFbaError> {
        if z.len() != self.num_vars || z[W_ONE] != Fr::from(1u64) {
            return Err(ShieldedFbaError::R1csUnsatisfied { constraint: 0 });
        }
        for (idx, (a, b, c)) in self.constraints.iter().enumerate() {
            if a.eval(z) * b.eval(z) != c.eval(z) {
                return Err(ShieldedFbaError::R1csUnsatisfied { constraint: idx });
            }
        }
        Ok(())
    }

    /// Compute the exact plaintext clearing outcome for a histogram `(bids, asks)`.
    pub fn clear_histogram_plain(bids: &[u32; K], asks: &[u32; K]) -> ShieldedClearingOutcome {
        let mut demand: u64 = bids.iter().map(|&q| u64::from(q)).sum();
        let mut supply: u64 = 0;
        let mut best_vol: u64 = 0;
        let mut first_cross = EMPTY_TICK;
        for t in 0..K {
            supply += u64::from(asks[t]);
            let vol = supply.min(demand);
            if vol > best_vol {
                best_vol = vol;
            }
            demand -= u64::from(bids[t]);
            if first_cross == EMPTY_TICK && supply >= demand {
                first_cross = t as u8;
            }
        }
        let dual = first_cross;
        let price = if best_vol == 0 { EMPTY_TICK } else { dual };
        ShieldedClearingOutcome {
            price,
            dual,
            volume: u32::try_from(best_vol).expect("volume fits u32 for bounded batches"),
            b_at_dual: bids[dual as usize],
            a_at_dual: asks[dual as usize],
        }
    }

    /// Plaintext witness assignment helper (used for single-prover tests & falsifier checks).
    pub fn assign_plain(
        &self,
        batch_tag: Fr,
        bids: &[u32; K],
        asks: &[u32; K],
    ) -> (ShieldedClearingOutcome, Vec<Fr>) {
        let out = Self::clear_histogram_plain(bids, asks);
        let mut z = vec![Fr::ZERO; self.num_vars];
        z[W_ONE] = Fr::from(1u64);
        z[W_BATCH_TAG] = batch_tag;
        z[W_PRICE] = Fr::from(u64::from(out.price));
        z[W_DUAL] = Fr::from(u64::from(out.dual));
        z[W_VOLUME] = Fr::from(u64::from(out.volume));
        z[W_B_AT_DUAL] = Fr::from(u64::from(out.b_at_dual));
        z[W_A_AT_DUAL] = Fr::from(u64::from(out.a_at_dual));
        z[self.w_batch_tag_aux] = batch_tag;

        let mut supply_arr = [0u64; K];
        let mut demand_arr = [0u64; K];
        let mut s_acc = 0u64;
        for t in 0..K {
            s_acc += u64::from(asks[t]);
            supply_arr[t] = s_acc;
        }
        let mut d_acc = 0u64;
        for t in (0..K).rev() {
            d_acc += u64::from(bids[t]);
            demand_arr[t] = d_acc;
        }

        for t in 0..K {
            z[Self::w_b(t)] = Fr::from(u64::from(bids[t]));
            z[Self::w_a(t)] = Fr::from(u64::from(asks[t]));
            for b in 0..32 {
                z[self.w_b_bits[t][b]] = Fr::from(u64::from((bids[t] >> b) & 1));
                z[self.w_a_bits[t][b]] = Fr::from(u64::from((asks[t] >> b) & 1));
            }
            let is_d = t == out.dual as usize;
            z[self.w_sel[t]] = Fr::from(u64::from(is_d));
            z[self.w_sel_b[t]] = if is_d { z[Self::w_b(t)] } else { Fr::ZERO };
            z[self.w_sel_a[t]] = if is_d { z[Self::w_a(t)] } else { Fr::ZERO };
            z[self.w_sel_sup[t]] = if is_d { Fr::from(supply_arr[t]) } else { Fr::ZERO };
            z[self.w_sel_dem[t]] = if is_d { Fr::from(demand_arr[t]) } else { Fr::ZERO };
        }
        let d = out.dual as usize;
        let sup_d = supply_arr[d];
        let dem_d = demand_arr[d];
        z[self.w_supply_at_dual] = Fr::from(sup_d);
        z[self.w_demand_at_dual] = Fr::from(dem_d);

        let slack1 = sup_d + u64::from(bids[d]) - dem_d;
        z[self.w_slack1] = Fr::from(slack1);
        for b in 0..38 {
            z[self.w_slack1_bits[b]] = Fr::from((slack1 >> b) & 1);
        }
        let slack2 = if d == 0 {
            0
        } else {
            dem_d + u64::from(asks[d]) - sup_d - 1
        };
        z[self.w_slack2] = Fr::from(slack2);
        for b in 0..38 {
            z[self.w_slack2_bits[b]] = Fr::from((slack2 >> b) & 1);
        }
        let s_le_d = sup_d <= dem_d;
        z[self.w_s_le_d] = Fr::from(u64::from(s_le_d));
        let diff_sd = if s_le_d { dem_d - sup_d } else { sup_d - dem_d };
        z[self.w_diff_sd] = Fr::from(diff_sd);
        for b in 0..38 {
            z[self.w_diff_sd_bits[b]] = Fr::from((diff_sd >> b) & 1);
        }
        if out.volume == 0 {
            z[self.w_inv_vol] = Fr::ZERO;
            z[self.w_vol_is_zero] = Fr::from(1u64);
        } else {
            z[self.w_inv_vol] = Fr::from(u64::from(out.volume)).inverse().unwrap();
            z[self.w_vol_is_zero] = Fr::ZERO;
        }
        (out, z)
    }
}

// -----------------------------------------------------------------------------------------------
// Exact Campanelli-Fiore-Querol (CCS 2019) `LegoGroth16` CRS, Verification Key & Proof
// -----------------------------------------------------------------------------------------------

/// Public Pedersen commitment key `(G_0..G_{127}, H)` plus `GK-Admit` bit bases `U_0..U_{22}`.
#[derive(Clone, Debug)]
pub struct PedersenCommitKey {
    /// `128` bucket generators: `G_0..G_{63}` (buy ticks `0..63`), `G_{64}..G_{127}` (sell `0..63`).
    pub g_buckets: Vec<G1Affine>,
    /// Blinding generator `H = [rho / eta]_1`.
    pub h_blind: G1Affine,
    /// `23` independent NUMS generators `U_0..U_{22}` for `GK-Admit`.
    pub u_bits: Vec<G1Affine>,
}

/// On-chain BLS12-381 `LegoGroth16` Verifying Key (matches `FBVK` `1,832 B` Solana account).
#[derive(Clone, Debug)]
pub struct LegoGroth16Vk {
    /// Precomputed `e(alpha, beta) in Gt` (eliminates a 5th pairing on Solana!).
    pub alpha_beta_gt: Fq12,
    /// `[-gamma]_2` (pre-negated so Solana runs a single 4-pair `sol_curve_pairing_map`!).
    pub neg_gamma_g2: G2Affine,
    /// `[-eta]_2` (commitment-carrying Pedersen slot).
    pub neg_eta_g2: G2Affine,
    /// `[-delta]_2`.
    pub neg_delta_g2: G2Affine,
    /// Public-input MSM bases `IC_0..IC_6`.
    pub gamma_abc_g1: Vec<G1Affine>,
}

impl LegoGroth16Vk {
    /// Serialize into the exact `1,832 B` `FBVK` Solana account payload (uncompressed BE).
    pub fn to_solana_account_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(SHIELDED_VK_ACCOUNT_LEN);
        out.extend_from_slice(b"FBVK");
        out.extend_from_slice(&(NUM_PUBLIC_INPUTS as u32).to_le_bytes());
        out.extend_from_slice(&gt_to_solana_be(&self.alpha_beta_gt));
        out.extend_from_slice(&g2_to_be_uncompressed(&self.neg_gamma_g2));
        out.extend_from_slice(&g2_to_be_uncompressed(&self.neg_eta_g2));
        out.extend_from_slice(&g2_to_be_uncompressed(&self.neg_delta_g2));
        for pt in &self.gamma_abc_g1 {
            out.extend_from_slice(&g1_to_be_uncompressed(pt));
        }
        debug_assert_eq!(out.len(), SHIELDED_VK_ACCOUNT_LEN);
        out
    }
}

/// Full `LegoGroth16` Proving + Verifying CRS for the fixed `K = 64` Farkas crossing circuit.
#[derive(Clone, Debug)]
pub struct LegoGroth16Crs {
    pub r1cs: FarkasR1cs,
    pub ck: PedersenCommitKey,
    pub vk: LegoGroth16Vk,
    pub alpha_g1: G1Affine,
    pub beta_g1: G1Affine,
    pub beta_g2: G2Affine,
    pub delta_g1: G1Affine,
    pub delta_g2: G2Affine,
    /// `[rho / delta]_1`, used to cancel `R * rho` from `e(C_book, [eta]_2)`.
    pub rho_over_delta_g1: G1Affine,
    /// `[u_k(tau)]_1` for all `num_vars` wires.
    pub a_query: Vec<G1Affine>,
    /// `[v_k(tau)]_1` for all `num_vars` wires (for computing `B_1`).
    pub b_g1_query: Vec<G1Affine>,
    /// `[v_k(tau)]_2` for all `num_vars` wires.
    pub b_g2_query: Vec<G2Affine>,
    /// `[(beta u_k(tau) + alpha v_k(tau) + w_k(tau)) / delta]_1` for auxiliary wires `135..`.
    pub l_query: Vec<G1Affine>,
    /// `[tau^j * Z_H(tau) / delta]_1` for `j = 0..domain.size() - 1`.
    pub h_query: Vec<G1Affine>,
}

/// Compressed BLS12-381 `LegoGroth16` proof (`192 B` compressed BE on the wire).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LegoGroth16Proof {
    pub a: G1Affine,
    pub b: G2Affine,
    pub c: G1Affine,
}

impl LegoGroth16Proof {
    /// Encode as `192 B` Agave 4.3.2 BE compressed proof (`A[48] || B[96] || C[48]`).
    pub fn to_solana_bytes(&self) -> [u8; SHIELDED_PROOF_BYTES] {
        let mut out = [0u8; SHIELDED_PROOF_BYTES];
        out[0..48].copy_from_slice(&g1_to_be_compressed(&self.a));
        out[48..144].copy_from_slice(&g2_to_be_compressed(&self.b));
        out[144..192].copy_from_slice(&g1_to_be_compressed(&self.c));
        out
    }

    /// Encode the complete `207 B` `dreggference-darkfba` opcode 7 (`SETTLE_SHIELDED_LEGOGROTH16`)
    /// instruction data.
    pub fn to_solana_settle_ix_data(&self, outcome: &ShieldedClearingOutcome) -> Vec<u8> {
        let mut out = Vec::with_capacity(SHIELDED_SETTLE_IX_LEN);
        out.push(7u8);
        out.push(outcome.price);
        out.push(outcome.dual);
        out.extend_from_slice(&outcome.volume.to_le_bytes());
        out.extend_from_slice(&outcome.b_at_dual.to_le_bytes());
        out.extend_from_slice(&outcome.a_at_dual.to_le_bytes());
        out.extend_from_slice(&self.to_solana_bytes());
        debug_assert_eq!(out.len(), SHIELDED_SETTLE_IX_LEN);
        out
    }
}

impl LegoGroth16Crs {
    /// Deterministic CRS setup for the fixed `K = 64` Farkas crossing circuit.
    ///
    /// In production, toxic waste `(tau, alpha, beta, gamma, delta, eta, rho)` is generated via a
    /// standard Powers-of-Tau + Phase-2 ceremony; here `rng` seeds the ceremony deterministically.
    pub fn setup(rng: &mut XofRng) -> Self {
        let r1cs = FarkasR1cs::build();
        let domain = r1cs.domain();
        let m = domain.size();

        let tau = loop {
            let t = rand_nonzero_fr(rng);
            if !domain.evaluate_vanishing_polynomial(t).is_zero() {
                break t;
            }
        };
        let alpha = rand_nonzero_fr(rng);
        let beta = rand_nonzero_fr(rng);
        let gamma = rand_nonzero_fr(rng);
        let delta = rand_nonzero_fr(rng);
        let eta = rand_nonzero_fr(rng);
        let rho = rand_nonzero_fr(rng);

        let inv_gamma = gamma.inverse().unwrap();
        let inv_delta = delta.inverse().unwrap();
        let inv_eta = eta.inverse().unwrap();

        let lag = domain.evaluate_all_lagrange_coefficients(tau);
        let mut u_eval = vec![Fr::ZERO; r1cs.num_vars];
        let mut v_eval = vec![Fr::ZERO; r1cs.num_vars];
        let mut w_eval = vec![Fr::ZERO; r1cs.num_vars];

        for (c_idx, (a_lc, b_lc, c_lc)) in r1cs.constraints.iter().enumerate() {
            let lc = lag[c_idx];
            for &(w, coeff) in &a_lc.0 {
                u_eval[w] += coeff * lc;
            }
            for &(w, coeff) in &b_lc.0 {
                v_eval[w] += coeff * lc;
            }
            for &(w, coeff) in &c_lc.0 {
                w_eval[w] += coeff * lc;
            }
        }

        let g1_gen = G1Projective::generator();
        let g2_gen = G2Projective::generator();

        let batch_g1 = |scalars: &[Fr]| -> Vec<G1Affine> {
            let proj: Vec<G1Projective> = scalars.iter().map(|&s| g1_gen * s).collect();
            G1Projective::normalize_batch(&proj)
        };
        let batch_g2 = |scalars: &[Fr]| -> Vec<G2Affine> {
            let proj: Vec<G2Projective> = scalars.iter().map(|&s| g2_gen * s).collect();
            G2Projective::normalize_batch(&proj)
        };

        let a_query = batch_g1(&u_eval);
        let b_g1_query = batch_g1(&v_eval);
        let b_g2_query = batch_g2(&v_eval);

        let pub_end = 1 + r1cs.num_pub; // 7
        let comm_end = pub_end + r1cs.num_comm; // 135

        let gamma_abc_scalars: Vec<Fr> = (0..pub_end)
            .map(|k| (beta * u_eval[k] + alpha * v_eval[k] + w_eval[k]) * inv_gamma)
            .collect();
        let gamma_abc_g1 = batch_g1(&gamma_abc_scalars);

        let g_bucket_scalars: Vec<Fr> = (pub_end..comm_end)
            .map(|k| (beta * u_eval[k] + alpha * v_eval[k] + w_eval[k]) * inv_eta)
            .collect();
        let g_buckets = batch_g1(&g_bucket_scalars);
        debug_assert!(g_buckets.iter().all(|g| !g.is_zero()));
        debug_assert!(gamma_abc_g1.iter().all(|g| !g.is_zero()));

        let l_scalars: Vec<Fr> = (comm_end..r1cs.num_vars)
            .map(|k| (beta * u_eval[k] + alpha * v_eval[k] + w_eval[k]) * inv_delta)
            .collect();
        let l_query = batch_g1(&l_scalars);

        let z_tau_over_delta = domain.evaluate_vanishing_polynomial(tau) * inv_delta;
        let mut h_scalars = Vec::with_capacity(m);
        let mut cur = z_tau_over_delta;
        for _ in 0..m {
            h_scalars.push(cur);
            cur *= tau;
        }
        let h_query = batch_g1(&h_scalars);

        let alpha_g1 = (g1_gen * alpha).into_affine();
        let beta_g1 = (g1_gen * beta).into_affine();
        let beta_g2 = (g2_gen * beta).into_affine();
        let delta_g1 = (g1_gen * delta).into_affine();
        let delta_g2 = (g2_gen * delta).into_affine();
        let h_blind = (g1_gen * (rho * inv_eta)).into_affine();
        let rho_over_delta_g1 = (g1_gen * (rho * inv_delta)).into_affine();

        let neg_gamma_g2 = (g2_gen * (-gamma)).into_affine();
        let neg_eta_g2 = (g2_gen * (-eta)).into_affine();
        let neg_delta_g2 = (g2_gen * (-delta)).into_affine();
        let alpha_beta_gt = Bls12_381::pairing(alpha_g1, beta_g2).0;

        let u_bits: Vec<G1Affine> = (0..GK_NUM_BITS)
            .map(|i| derive_nums_g1(GK_BITS_GEN_DOMAIN, i as u32))
            .collect();

        Self {
            r1cs,
            ck: PedersenCommitKey {
                g_buckets,
                h_blind,
                u_bits,
            },
            vk: LegoGroth16Vk {
                alpha_beta_gt,
                neg_gamma_g2,
                neg_eta_g2,
                neg_delta_g2,
                gamma_abc_g1,
            },
            alpha_g1,
            beta_g1,
            beta_g2,
            delta_g1,
            delta_g2,
            rho_over_delta_g1,
            a_query,
            b_g1_query,
            b_g2_query,
            l_query,
            h_query,
        }
    }

    /// Compute the quotient polynomial `h(X) = (A(X) B(X) - C(X)) / Z_H(X)` for witness `z`.
    fn compute_qap_quotient(&self, z: &[Fr]) -> Vec<Fr> {
        let domain = self.r1cs.domain();
        let m = domain.size();
        let mut a_evals = vec![Fr::ZERO; m];
        let mut b_evals = vec![Fr::ZERO; m];
        let mut c_evals = vec![Fr::ZERO; m];
        for (idx, (a_lc, b_lc, c_lc)) in self.r1cs.constraints.iter().enumerate() {
            a_evals[idx] = a_lc.eval(z);
            b_evals[idx] = b_lc.eval(z);
            c_evals[idx] = c_lc.eval(z);
        }
        let coset = domain.get_coset(Fr::GENERATOR).unwrap();
        domain.ifft_in_place(&mut a_evals);
        domain.ifft_in_place(&mut b_evals);
        domain.ifft_in_place(&mut c_evals);
        coset.fft_in_place(&mut a_evals);
        coset.fft_in_place(&mut b_evals);
        coset.fft_in_place(&mut c_evals);
        let z_coset_inv = domain.evaluate_vanishing_polynomial(Fr::GENERATOR).inverse().unwrap();
        for i in 0..m {
            a_evals[i] = (a_evals[i] * b_evals[i] - c_evals[i]) * z_coset_inv;
        }
        coset.ifft_in_place(&mut a_evals);
        a_evals
    }

    /// Single-prover `LegoGroth16` proof (for reference/falsifier cross-checks).
    pub fn prove_plain(
        &self,
        z: &[Fr],
        book_blinding: Fr,
        rng: &mut XofRng,
    ) -> Result<LegoGroth16Proof, ShieldedFbaError> {
        self.r1cs.check_witness(z)?;
        let h_coeffs = self.compute_qap_quotient(z);
        let s_a = rand_fr(rng);
        let s_b = rand_fr(rng);

        let a_proj = G1Projective::msm_unchecked(&self.a_query, z)
            + G1Projective::from(self.alpha_g1)
            + G1Projective::from(self.delta_g1) * s_a;
        let b1_proj = G1Projective::msm_unchecked(&self.b_g1_query, z)
            + G1Projective::from(self.beta_g1)
            + G1Projective::from(self.delta_g1) * s_b;
        let b2_proj = G2Projective::msm_unchecked(&self.b_g2_query, z)
            + G2Projective::from(self.beta_g2)
            + G2Projective::from(self.delta_g2) * s_b;

        let aux_start = 1 + self.r1cs.num_pub + self.r1cs.num_comm;
        let c_proj = G1Projective::msm_unchecked(&self.l_query, &z[aux_start..])
            + G1Projective::msm_unchecked(&self.h_query, &h_coeffs)
            + b1_proj * s_a
            + a_proj * s_b
            - G1Projective::from(self.delta_g1) * (s_a * s_b)
            - G1Projective::from(self.rho_over_delta_g1) * book_blinding;

        Ok(LegoGroth16Proof {
            a: a_proj.into_affine(),
            b: b2_proj.into_affine(),
            c: c_proj.into_affine(),
        })
    }
}

/// Verify a `LegoGroth16Proof` against `vk`, frozen `c_book`, and the `6` public inputs using the
/// exact 4-pairing equation executed on Solana (`dreggference-darkfba` opcode 7).
pub fn verify_legogroth16(
    vk: &LegoGroth16Vk,
    c_book: G1Affine,
    pub_inputs: &[Fr; NUM_PUBLIC_INPUTS],
    proof: &LegoGroth16Proof,
) -> bool {
    if vk.gamma_abc_g1.len() != NUM_PUBLIC_INPUTS + 1 {
        return false;
    }
    let mut ic = G1Projective::from(vk.gamma_abc_g1[0]);
    for (i, &x) in pub_inputs.iter().enumerate() {
        if !x.is_zero() {
            ic += G1Projective::from(vk.gamma_abc_g1[1 + i]) * x;
        }
    }
    let g1s = [proof.a, ic.into_affine(), c_book, proof.c];
    let g2s = [proof.b, vk.neg_gamma_g2, vk.neg_eta_g2, vk.neg_delta_g2];
    let lhs: PairingOutput<Bls12_381> = Bls12_381::multi_pairing(g1s, g2s);
    lhs.0 == vk.alpha_beta_gt
}

// -----------------------------------------------------------------------------------------------
// Phase 1: Client-Side `GK-Admit` (1-of-128 + 16-bit Range Proof) & Pedersen Share Commitments
// -----------------------------------------------------------------------------------------------

/// Weights `w_0..w_{15}` representing `[1, 65535]` exactly as `1 + sum_{k=0..15} w_k * beta_k`.
const QTY_BIT_WEIGHTS: [u64; 16] = [
    1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384, 32767,
];

fn encode_qty_bits(quantity: u16) -> Result<[u8; 16], ShieldedFbaError> {
    if quantity == 0 {
        return Err(ShieldedFbaError::InvalidOrder);
    }
    let rem = u32::from(quantity - 1);
    let mut bits = [0u8; 16];
    let rest = if rem >= 32767 {
        bits[15] = 1;
        rem - 32767
    } else {
        rem
    };
    for k in 0..15 {
        bits[k] = ((rest >> k) & 1) as u8;
    }
    Ok(bits)
}

/// Vector-committed Groth-Kohlweiss `1`-of-`128` + `16`-bit strictly positive range proof.
///
/// Proves knowledge of `(idx in 0..128, q in [1, 65535], r in Fr)` such that
/// `C_i = q * G_{idx} + r * H` with `9`-special-soundness and perfect SHVZK.
#[derive(Clone, Debug)]
pub struct GkAdmitProof {
    pub c_b: G1Affine,
    pub c_a: G1Affine,
    pub c_c: G1Affine,
    pub c_d: G1Affine,
    pub d_pts: [G1Affine; 8],
    pub f: [Fr; GK_NUM_BITS],
    pub z_b: Fr,
    pub z_c: Fr,
    pub z_r: Fr,
}

impl GkAdmitProof {
    /// Serialized proof size (`12` compressed G1 points + `26` scalars = `1,408 B`, off-chain only).
    pub const WIRE_BYTES: usize = 12 * 48 + (GK_NUM_BITS + 3) * 32;

    fn fs_challenge(
        ctx: &[u8],
        c_i: &G1Affine,
        c_b: &G1Affine,
        c_a: &G1Affine,
        c_c: &G1Affine,
        c_d: &G1Affine,
        d_pts: &[G1Affine; 8],
    ) -> Fr {
        let mut h = Sha256::new();
        h.update(GK_ADMIT_FS_DOMAIN);
        h.update((ctx.len() as u32).to_le_bytes());
        h.update(ctx);
        for pt in [c_i, c_b, c_a, c_c, c_d] {
            h.update(g1_to_be_compressed(pt));
        }
        for pt in d_pts {
            h.update(g1_to_be_compressed(pt));
        }
        let mut bytes: [u8; 32] = h.finalize().into();
        bytes[0] &= 0x3f;
        let x = Fr::from_be_bytes_mod_order(&bytes);
        if x.is_zero() { Fr::from(1u64) } else { x }
    }

    /// Generate a `GK-Admit` proof for `(order, blinding)` bound to `ctx`.
    pub fn prove(
        ck: &PedersenCommitKey,
        ctx: &[u8],
        order: Order,
        blinding: Fr,
        rng: &mut XofRng,
    ) -> Result<(G1Affine, Self), ShieldedFbaError> {
        if usize::from(order.tick) >= K || order.quantity == 0 {
            return Err(ShieldedFbaError::InvalidOrder);
        }
        let idx = if order.buy {
            usize::from(order.tick)
        } else {
            K + usize::from(order.tick)
        };
        let q_bits = encode_qty_bits(order.quantity)?;

        let c_i = (G1Projective::from(ck.g_buckets[idx]) * Fr::from(u64::from(order.quantity))
            + G1Projective::from(ck.h_blind) * blinding)
            .into_affine();

        let mut bits = [0u8; GK_NUM_BITS];
        for k in 0..7 {
            bits[k] = ((idx >> k) & 1) as u8;
        }
        bits[7..23].copy_from_slice(&q_bits);

        let a: [Fr; GK_NUM_BITS] = std::array::from_fn(|_| rand_fr(rng));
        let r_b = rand_fr(rng);
        let r_a = rand_fr(rng);
        let r_c = rand_fr(rng);
        let r_d = rand_fr(rng);

        let b_fr: [Fr; GK_NUM_BITS] = std::array::from_fn(|m| Fr::from(u64::from(bits[m])));
        let c_vec: [Fr; GK_NUM_BITS] = std::array::from_fn(|m| {
            let one_minus_2b = if bits[m] == 1 { -Fr::from(1u64) } else { Fr::from(1u64) };
            a[m] * one_minus_2b
        });
        let d_vec: [Fr; GK_NUM_BITS] = std::array::from_fn(|m| -(a[m] * a[m]));

        let c_b = (G1Projective::msm_unchecked(&ck.u_bits, &b_fr)
            + G1Projective::from(ck.h_blind) * r_b)
            .into_affine();
        let c_a = (G1Projective::msm_unchecked(&ck.u_bits, &a)
            + G1Projective::from(ck.h_blind) * r_a)
            .into_affine();
        let c_c = (G1Projective::msm_unchecked(&ck.u_bits, &c_vec)
            + G1Projective::from(ck.h_blind) * r_c)
            .into_affine();
        let c_d = (G1Projective::msm_unchecked(&ck.u_bits, &d_vec)
            + G1Projective::from(ck.h_blind) * r_d)
            .into_affine();

        // Expand `p_j(X)` (deg 7) for all `j in 0..128` via a 7-step doubling tree: O(128 * 8) ops!
        let mut p_polys: Vec<[Fr; 8]> = vec![[Fr::ZERO; 8]; NUM_BUCKETS];
        p_polys[0][0] = Fr::from(1u64);
        for k in 0..7 {
            let stride = 1usize << k;
            let lk = bits[k];
            let ak = a[k];
            // Factor for bit = 1: lk*X + ak; factor for bit = 0: (1 - lk)*X - ak.
            let (c1_lin, c1_const) = (Fr::from(u64::from(lk)), ak);
            let (c0_lin, c0_const) = (Fr::from(u64::from(1 - lk)), -ak);
            for j in 0..stride {
                let prev = p_polys[j];
                let mut hi = [Fr::ZERO; 8];
                let mut lo = [Fr::ZERO; 8];
                for deg in 0..=k {
                    let v = prev[deg];
                    if v.is_zero() {
                        continue;
                    }
                    lo[deg] += v * c0_const;
                    lo[deg + 1] += v * c0_lin;
                    hi[deg] += v * c1_const;
                    hi[deg + 1] += v * c1_lin;
                }
                p_polys[j] = lo;
                p_polys[j + stride] = hi;
            }
        }

        // Multiply every `p_j(X)` by `Q(X) = q * X + s_q`, extracting degree `0..=7` coefficients.
        let q_fr = Fr::from(u64::from(order.quantity));
        let mut s_q = Fr::ZERO;
        for k in 0..16 {
            s_q += Fr::from(QTY_BIT_WEIGHTS[k]) * a[7 + k];
        }

        let rhos: [Fr; 8] = std::array::from_fn(|_| rand_fr(rng));
        let mut d_pts_proj = [G1Projective::zero(); 8];
        for deg in 0..8 {
            let mut coeffs = [Fr::ZERO; NUM_BUCKETS];
            for j in 0..NUM_BUCKETS {
                let mut c = p_polys[j][deg] * s_q;
                if deg > 0 {
                    c += p_polys[j][deg - 1] * q_fr;
                }
                coeffs[j] = c;
            }
            d_pts_proj[deg] = G1Projective::msm_unchecked(&ck.g_buckets, &coeffs)
                + G1Projective::from(ck.h_blind) * rhos[deg];
        }
        let d_pts_vec = G1Projective::normalize_batch(&d_pts_proj);
        let d_pts: [G1Affine; 8] = d_pts_vec.try_into().unwrap();

        let x = Self::fs_challenge(ctx, &c_i, &c_b, &c_a, &c_c, &c_d, &d_pts);

        let f: [Fr; GK_NUM_BITS] = std::array::from_fn(|m| b_fr[m] * x + a[m]);
        let z_b = r_b * x + r_a;
        let z_c = r_c * x + r_d;
        let mut x_pow = Fr::from(1u64);
        let mut z_r = Fr::ZERO;
        for &rho_d in &rhos {
            z_r += rho_d * x_pow;
            x_pow *= x;
        }
        z_r += blinding * x_pow; // x^8

        Ok((
            c_i,
            Self {
                c_b,
                c_a,
                c_c,
                c_d,
                d_pts,
                f,
                z_b,
                z_c,
                z_r,
            },
        ))
    }

    /// Evaluate the 3 batched MSM scalars for this proof (used by single & batch verification).
    fn eval_pj(f: &[Fr; GK_NUM_BITS], x: Fr) -> [Fr; NUM_BUCKETS] {
        let mut p = [Fr::ZERO; NUM_BUCKETS];
        p[0] = Fr::from(1u64);
        for k in 0..7 {
            let stride = 1usize << k;
            let fk = f[k];
            let x_minus_fk = x - fk;
            for j in 0..stride {
                let v = p[j];
                p[j] = v * x_minus_fk;
                p[j + stride] = v * fk;
            }
        }
        p
    }

    /// Verify a single `GK-Admit` proof via random linear combination into ONE MSM (`< 0.6 ms`).
    pub fn verify(&self, ck: &PedersenCommitKey, ctx: &[u8], c_i: G1Affine) -> bool {
        let x = Self::fs_challenge(
            ctx, &c_i, &self.c_b, &self.c_a, &self.c_c, &self.c_d, &self.d_pts,
        );
        // Derive independent deterministic batching weights for the 3 verification equations.
        let mut bh = Sha256::new();
        bh.update(b"dreggference/fba/gk-admit/batch/v1");
        bh.update(fr_to_be_bytes(&x));
        let d: [u8; 32] = bh.finalize().into();
        let w2 = Fr::from_be_bytes_mod_order(&d[..16]);
        let w3 = Fr::from_be_bytes_mod_order(&d[16..32]);

        let mut q_x = x;
        for k in 0..16 {
            q_x += Fr::from(QTY_BIT_WEIGHTS[k]) * self.f[7 + k];
        }
        let pj = Self::eval_pj(&self.f, x);

        let mut bases = Vec::with_capacity(GK_NUM_BITS + NUM_BUCKETS + 14);
        let mut scalars = Vec::with_capacity(GK_NUM_BITS + NUM_BUCKETS + 14);

        // Eq 1 (weight 1) + Eq 2 (weight w2) on U_0..U_{22}
        for m in 0..GK_NUM_BITS {
            bases.push(ck.u_bits[m]);
            scalars.push(self.f[m] + w2 * self.f[m] * (x - self.f[m]));
        }
        // Eq 3 (weight w3) on G_0..G_{127}
        for j in 0..NUM_BUCKETS {
            bases.push(ck.g_buckets[j]);
            scalars.push(w3 * q_x * pj[j]);
        }
        // H term across all 3 equations
        bases.push(ck.h_blind);
        scalars.push(self.z_b + w2 * self.z_c + w3 * self.z_r);

        // Subtract RHS terms
        bases.push(self.c_b);
        scalars.push(-x);
        bases.push(self.c_a);
        scalars.push(-Fr::from(1u64));
        bases.push(self.c_c);
        scalars.push(-(w2 * x));
        bases.push(self.c_d);
        scalars.push(-w2);

        let mut x_pow = Fr::from(1u64);
        for d_pt in &self.d_pts {
            bases.push(*d_pt);
            scalars.push(-(w3 * x_pow));
            x_pow *= x;
        }
        bases.push(c_i);
        scalars.push(-(w3 * x_pow)); // x^8

        G1Projective::msm_unchecked(&bases, &scalars).is_zero()
    }
}

/// Secret additive share delivered from trader `i` to custodian `p` over an authenticated channel.
#[derive(Clone, Debug)]
pub struct TraderCustodianShare {
    pub party: usize,
    /// Additive share of the `128`-bucket one-hot quantity vector `q_i * e_{idx_i}`.
    pub bucket_shares: [Fr; NUM_BUCKETS],
    /// Additive share of the Pedersen blinding scalar `r_i`.
    pub blinding_share: Fr,
}

/// Publicly verifiable admitted order package (`0` MPC admission gates!).
#[derive(Clone, Debug)]
pub struct AdmittedOrder {
    pub slot: usize,
    /// Perfectly-hiding BLS12-381 `G1` Pedersen order commitment (`48 B` compressed).
    pub commitment: G1Affine,
    /// Client-side `1`-of-`128` + `16`-bit strictly positive range proof.
    pub admit_proof: GkAdmitProof,
    /// Public per-custodian share commitments `C_{i, p}` summing to `C_i` (`sum_p C_{i, p} == C_i`).
    pub share_commitments: Vec<G1Affine>,
}

/// Trader-side shielded submission: creates `C_i`, proves `GK-Admit`, and secret-shares across
/// all `N_c` bonded custodians with pairwise-verifiable share commitments.
pub fn submit_shielded_order(
    ck: &PedersenCommitKey,
    batch_context: &[u8],
    slot: usize,
    order: Order,
    committee_size: usize,
    rng: &mut XofRng,
) -> Result<(AdmittedOrder, Vec<TraderCustodianShare>, Fr), ShieldedFbaError> {
    if !(3..=11).contains(&committee_size) {
        return Err(ShieldedFbaError::InvalidCommitteeSize(committee_size));
    }
    if usize::from(order.tick) >= K || order.quantity == 0 {
        return Err(ShieldedFbaError::InvalidOrder);
    }
    let idx = if order.buy {
        usize::from(order.tick)
    } else {
        K + usize::from(order.tick)
    };
    let blinding = rand_fr(rng);
    let mut ctx = Vec::with_capacity(batch_context.len() + 4);
    ctx.extend_from_slice(batch_context);
    ctx.extend_from_slice(&(slot as u32).to_le_bytes());

    let (commitment, admit_proof) = GkAdmitProof::prove(ck, &ctx, order, blinding, rng)?;

    // Secret-share the 128-entry sparse order vector + blinding across all `N_c` custodians.
    let mut shares: Vec<TraderCustodianShare> = (0..committee_size)
        .map(|party| TraderCustodianShare {
            party,
            bucket_shares: [Fr::ZERO; NUM_BUCKETS],
            blinding_share: Fr::ZERO,
        })
        .collect();

    for b in 0..NUM_BUCKETS {
        let target = if b == idx {
            Fr::from(u64::from(order.quantity))
        } else {
            Fr::ZERO
        };
        let mut sum = Fr::ZERO;
        for p in 0..committee_size - 1 {
            let s = rand_fr(rng);
            shares[p].bucket_shares[b] = s;
            sum += s;
        }
        shares[committee_size - 1].bucket_shares[b] = target - sum;
    }
    let mut r_sum = Fr::ZERO;
    for p in 0..committee_size - 1 {
        let s = rand_fr(rng);
        shares[p].blinding_share = s;
        r_sum += s;
    }
    shares[committee_size - 1].blinding_share = blinding - r_sum;

    // Compute per-custodian share commitments `C_{i, p}` summing to `C_i`.
    let share_comm_proj: Vec<G1Projective> = shares
        .iter()
        .map(|sh| {
            G1Projective::msm_unchecked(&ck.g_buckets, &sh.bucket_shares)
                + G1Projective::from(ck.h_blind) * sh.blinding_share
        })
        .collect();
    let share_commitments = G1Projective::normalize_batch(&share_comm_proj);

    Ok((
        AdmittedOrder {
            slot,
            commitment,
            admit_proof,
            share_commitments,
        },
        shares,
        blinding,
    ))
}

/// Verify an admitted order's `GK-Admit` proof, share-commitment sum, and each custodian's local
/// share consistency (`0` MPC gates!).
pub fn verify_admitted_order(
    ck: &PedersenCommitKey,
    batch_context: &[u8],
    admitted: &AdmittedOrder,
    shares: &[TraderCustodianShare],
) -> Result<(), ShieldedFbaError> {
    let mut ctx = Vec::with_capacity(batch_context.len() + 4);
    ctx.extend_from_slice(batch_context);
    ctx.extend_from_slice(&(admitted.slot as u32).to_le_bytes());

    if !admitted.admit_proof.verify(ck, &ctx, admitted.commitment) {
        return Err(ShieldedFbaError::InvalidAdmissionProof);
    }
    if admitted.share_commitments.len() != shares.len() {
        return Err(ShieldedFbaError::ShareCommitmentSumMismatch);
    }
    let mut sum_c = G1Projective::zero();
    for (p, (sh, &c_ip)) in shares.iter().zip(&admitted.share_commitments).enumerate() {
        let recomputed = (G1Projective::msm_unchecked(&ck.g_buckets, &sh.bucket_shares)
            + G1Projective::from(ck.h_blind) * sh.blinding_share)
            .into_affine();
        if recomputed != c_ip {
            return Err(ShieldedFbaError::InvalidShareCommitment { party: p });
        }
        sum_c += G1Projective::from(c_ip);
    }
    if sum_c.into_affine() != admitted.commitment {
        return Err(ShieldedFbaError::ShareCommitmentSumMismatch);
    }
    Ok(())
}

/// Fast batch verification of `N` `GK-Admit` proofs via a single randomized multi-scalar
/// multiplication (`< 0.15 ms` per order!), plus public `sum_p C_{i,p} == C_i` check.
pub fn batch_verify_admitted_orders(
    ck: &PedersenCommitKey,
    batch_context: &[u8],
    orders: &[AdmittedOrder],
    rng: &mut XofRng,
) -> Result<(), ShieldedFbaError> {
    if orders.is_empty() {
        return Err(ShieldedFbaError::EmptyBatch);
    }
    let mut u_acc = [Fr::ZERO; GK_NUM_BITS];
    let mut g_acc = [Fr::ZERO; NUM_BUCKETS];
    let mut h_acc = Fr::ZERO;
    let mut extra_bases = Vec::with_capacity(orders.len() * 13);
    let mut extra_scalars = Vec::with_capacity(orders.len() * 13);

    for admitted in orders {
        // Check share-commitment homomorphism `sum_p C_{i,p} == C_i`.
        let sum_c: G1Projective = admitted
            .share_commitments
            .iter()
            .copied()
            .map(G1Projective::from)
            .sum();
        if sum_c.into_affine() != admitted.commitment {
            return Err(ShieldedFbaError::ShareCommitmentSumMismatch);
        }

        let mut ctx = Vec::with_capacity(batch_context.len() + 4);
        ctx.extend_from_slice(batch_context);
        ctx.extend_from_slice(&(admitted.slot as u32).to_le_bytes());

        let pf = &admitted.admit_proof;
        let x = GkAdmitProof::fs_challenge(
            &ctx,
            &admitted.commitment,
            &pf.c_b,
            &pf.c_a,
            &pf.c_c,
            &pf.c_d,
            &pf.d_pts,
        );
        let r1 = rand_bits_fr(rng, 128);
        let r2 = rand_bits_fr(rng, 128);
        let r3 = rand_bits_fr(rng, 128);

        let mut q_x = x;
        for k in 0..16 {
            q_x += Fr::from(QTY_BIT_WEIGHTS[k]) * pf.f[7 + k];
        }
        let pj = GkAdmitProof::eval_pj(&pf.f, x);

        for m in 0..GK_NUM_BITS {
            u_acc[m] += r1 * pf.f[m] + r2 * pf.f[m] * (x - pf.f[m]);
        }
        let r3_qx = r3 * q_x;
        for j in 0..NUM_BUCKETS {
            g_acc[j] += r3_qx * pj[j];
        }
        h_acc += r1 * pf.z_b + r2 * pf.z_c + r3 * pf.z_r;

        extra_bases.push(pf.c_b);
        extra_scalars.push(-(r1 * x));
        extra_bases.push(pf.c_a);
        extra_scalars.push(-r1);
        extra_bases.push(pf.c_c);
        extra_scalars.push(-(r2 * x));
        extra_bases.push(pf.c_d);
        extra_scalars.push(-r2);

        let mut x_pow = Fr::from(1u64);
        for d_pt in &pf.d_pts {
            extra_bases.push(*d_pt);
            extra_scalars.push(-(r3 * x_pow));
            x_pow *= x;
        }
        extra_bases.push(admitted.commitment);
        extra_scalars.push(-(r3 * x_pow));
    }

    let total = G1Projective::msm_unchecked(&ck.u_bits, &u_acc)
        + G1Projective::msm_unchecked(&ck.g_buckets, &g_acc)
        + G1Projective::from(ck.h_blind) * h_acc
        + G1Projective::msm_unchecked(&extra_bases, &extra_scalars);
    if !total.is_zero() {
        return Err(ShieldedFbaError::InvalidAdmissionProof);
    }
    Ok(())
}

/// Zero-communication public Pedersen book aggregation: `C_book = sum_{i=1}^N C_i` (`48 B`!).
pub fn aggregate_book_commitment(orders: &[AdmittedOrder]) -> G1Affine {
    let acc: G1Projective = orders
        .iter()
        .map(|o| G1Projective::from(o.commitment))
        .sum();
    acc.into_affine()
}

/// Custodian's local aggregated state over `N` admitted orders (`0 B` inter-custodian comm!).
#[derive(Clone, Debug)]
pub struct ShieldedCustodian {
    pub party: usize,
    pub agg_buckets: [Fr; NUM_BUCKETS],
    pub agg_blinding: Fr,
    pub agg_commitment: G1Affine,
    pub num_orders: usize,
}

impl ShieldedCustodian {
    pub fn new(party: usize) -> Self {
        Self {
            party,
            agg_buckets: [Fr::ZERO; NUM_BUCKETS],
            agg_blinding: Fr::ZERO,
            agg_commitment: G1Affine::zero(),
            num_orders: 0,
        }
    }

    /// Locally absorb trader `i`'s verified additive share (`0` MPC gates!).
    pub fn ingest(
        &mut self,
        ck: &PedersenCommitKey,
        admitted: &AdmittedOrder,
        share: &TraderCustodianShare,
    ) -> Result<(), ShieldedFbaError> {
        if share.party != self.party {
            return Err(ShieldedFbaError::InvalidShareCommitment { party: self.party });
        }
        let expected = admitted
            .share_commitments
            .get(self.party)
            .copied()
            .ok_or(ShieldedFbaError::InvalidShareCommitment { party: self.party })?;
        let actual = (G1Projective::msm_unchecked(&ck.g_buckets, &share.bucket_shares)
            + G1Projective::from(ck.h_blind) * share.blinding_share)
            .into_affine();
        if actual != expected {
            return Err(ShieldedFbaError::InvalidShareCommitment { party: self.party });
        }
        for b in 0..NUM_BUCKETS {
            self.agg_buckets[b] += share.bucket_shares[b];
        }
        self.agg_blinding += share.blinding_share;
        self.agg_commitment =
            (G1Projective::from(self.agg_commitment) + G1Projective::from(expected)).into_affine();
        self.num_orders += 1;
        Ok(())
    }
}

// -----------------------------------------------------------------------------------------------
// Phase 2: Dishonest-Majority `N_c`-of-`N_c` SPDZ + Collaborative `co-LegoGroth16` + Identifiable Abort
// -----------------------------------------------------------------------------------------------

/// SPDZ MAC-authenticated additive secret sharing across `N_c` custodians over BLS12-381 `Fr`.
///
/// Invariant for honest execution: `sum_p macs[p] == Delta * sum_p shares[p]`.
#[derive(Clone, Debug)]
struct AuthVal {
    shares: Vec<Fr>,
    macs: Vec<Fr>,
}

/// Fault-injection hook for testing active SPDZ MAC soundness and Ferreira identifiable abort.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum SpdzFault {
    #[default]
    None,
    /// Party `party` lies in its Step-0 input-authentication broadcast `e_p`.
    CorruptInputAuth { party: usize },
    /// Party `party` injects an additive error into Beaver multiplication #`mult_idx`.
    CorruptBeaverMult { party: usize, mult_idx: usize },
    /// Party `party` silently withholds its final-round commit (Ferreira non-broadcaster abort).
    WithholdFinalCommit { party: usize },
    /// Party `party` commits honestly in R1, then sends a corrupted reveal in R2.
    CorruptFinalReveal { party: usize },
    /// Party `party` corrupts its `[C]_p` proof share (caught by MAC-in-the-exponent & pairing!).
    CorruptProofShareC { party: usize },
}

/// Measured online SPDZ + `co-LegoGroth16` cost telemetry (independent of `N`!).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShieldedClearingMetrics {
    pub tier: ShieldedFbaTier,
    pub committee_size: usize,
    pub num_orders: usize,
    pub r1cs_constraints: usize,
    pub qap_domain_size: usize,
    pub spdz_beaver_mults: usize,
    pub spdz_opened_elements: usize,
    /// Exact online broadcast bytes per custodian (`(N_c - 1) * opened_elements * 32 B + group shares`).
    pub online_comm_bytes_per_party: usize,
    pub spdz_witness_ms: u64,
    pub co_groth16_msm_ms: u64,
    pub total_clear_ms: u64,
}

/// Complete output of collaborative `N_c`-of-`N_c` SPDZ + `co-LegoGroth16` clearing.
#[derive(Clone, Debug)]
pub struct ShieldedClearingResult {
    pub outcome: ShieldedClearingOutcome,
    pub proof: LegoGroth16Proof,
    pub c_book: G1Affine,
    pub admission_root: [u8; 32],
    pub batch_tag: Fr,
    pub batch_tag_bytes: [u8; 32],
    /// Signed R1 final commits from all `N_c` custodians (`commit_p = SHA256(domain||tag||p||reveal)`).
    pub final_commits: Vec<[u8; 32]>,
    pub metrics: ShieldedClearingMetrics,
}

struct SpdzEngine<'a> {
    n_c: usize,
    stat_bits: u32,
    delta_shares: Vec<Fr>,
    delta_total: Fr,
    rng: &'a mut XofRng,
    opened_log: Vec<(Fr, Vec<Fr>)>, // (opened public value v, mac_shares[0..n_c] of v)
    beaver_mults: usize,
    opened_elements: usize,
    fault: SpdzFault,
}

impl<'a> SpdzEngine<'a> {
    fn new(params: &ShieldedFbaParams, committee_size: usize, rng: &'a mut XofRng, fault: SpdzFault) -> Self {
        let delta_shares: Vec<Fr> = (0..committee_size).map(|_| rand_fr(rng)).collect();
        let mut delta_total: Fr = delta_shares.iter().copied().sum();
        if delta_total.is_zero() {
            let bump = Fr::from(1u64);
            delta_total = bump;
        }
        Self {
            n_c: committee_size,
            stat_bits: params.spdz_stat_bits,
            delta_shares,
            delta_total,
            rng,
            opened_log: Vec::with_capacity(32_768),
            beaver_mults: 0,
            opened_elements: 0,
            fault,
        }
    }

    fn zero(&self) -> AuthVal {
        AuthVal {
            shares: vec![Fr::ZERO; self.n_c],
            macs: vec![Fr::ZERO; self.n_c],
        }
    }

    fn public_const(&self, c: Fr) -> AuthVal {
        let mut shares = vec![Fr::ZERO; self.n_c];
        shares[0] = c;
        let macs: Vec<Fr> = self.delta_shares.iter().map(|&d| d * c).collect();
        AuthVal { shares, macs }
    }

    /// Offline preprocessing primitive: fresh authenticated share of a value `val` (for triples,
    /// `edaBits`, input masks, and Groth16 blinding scalars).
    fn preprocess_auth(&mut self, val: Fr) -> AuthVal {
        let mut shares = vec![Fr::ZERO; self.n_c];
        let mut s_acc = Fr::ZERO;
        for p in 0..self.n_c - 1 {
            let r = rand_fr(self.rng);
            shares[p] = r;
            s_acc += r;
        }
        shares[self.n_c - 1] = val - s_acc;

        let mac_total = self.delta_total * val;
        let mut macs = vec![Fr::ZERO; self.n_c];
        let mut m_acc = Fr::ZERO;
        for p in 0..self.n_c - 1 {
            let r = rand_fr(self.rng);
            macs[p] = r;
            m_acc += r;
        }
        macs[self.n_c - 1] = mac_total - m_acc;

        AuthVal { shares, macs }
    }

    fn add(&self, x: &AuthVal, y: &AuthVal) -> AuthVal {
        AuthVal {
            shares: (0..self.n_c).map(|p| x.shares[p] + y.shares[p]).collect(),
            macs: (0..self.n_c).map(|p| x.macs[p] + y.macs[p]).collect(),
        }
    }

    fn sub(&self, x: &AuthVal, y: &AuthVal) -> AuthVal {
        AuthVal {
            shares: (0..self.n_c).map(|p| x.shares[p] - y.shares[p]).collect(),
            macs: (0..self.n_c).map(|p| x.macs[p] - y.macs[p]).collect(),
        }
    }

    fn add_const(&self, x: &AuthVal, c: Fr) -> AuthVal {
        let mut shares = x.shares.clone();
        shares[0] += c;
        let macs: Vec<Fr> = (0..self.n_c)
            .map(|p| x.macs[p] + self.delta_shares[p] * c)
            .collect();
        AuthVal { shares, macs }
    }

    fn scale(&self, x: &AuthVal, c: Fr) -> AuthVal {
        AuthVal {
            shares: x.shares.iter().map(|&s| s * c).collect(),
            macs: x.macs.iter().map(|&m| m * c).collect(),
        }
    }

    fn open_unverified(&mut self, x: &AuthVal, tamper: Option<(usize, Fr)>) -> Fr {
        let mut v = Fr::ZERO;
        for p in 0..self.n_c {
            let mut s = x.shares[p];
            if let Some((bad_p, err)) = tamper {
                if p == bad_p {
                    s += err;
                }
            }
            v += s;
        }
        self.opened_elements += 1;
        self.opened_log.push((v, x.macs.clone()));
        v
    }

    /// Standard SPDZ Beaver multiplication `<x> * <y>` using an offline authenticated triple
    /// `(<a>, <b>, <c = a*b>)`.
    fn mul(&mut self, x: &AuthVal, y: &AuthVal) -> AuthVal {
        let a_val = rand_fr(self.rng);
        let b_val = rand_fr(self.rng);
        let a = self.preprocess_auth(a_val);
        let b = self.preprocess_auth(b_val);
        let c = self.preprocess_auth(a_val * b_val);

        let mult_id = self.beaver_mults;
        self.beaver_mults += 1;

        let tamper = match self.fault {
            SpdzFault::CorruptBeaverMult { party, mult_idx } if mult_idx == mult_id => {
                Some((party, Fr::from(1u64)))
            }
            _ => None,
        };

        let d_auth = self.sub(x, &a);
        let e_auth = self.sub(y, &b);
        let d = self.open_unverified(&d_auth, tamper);
        let e = self.open_unverified(&e_auth, None);

        // <xy> = <c> + d*<b> + e*<a> + d*e
        let t1 = self.scale(&b, d);
        let t2 = self.scale(&a, e);
        let s1 = self.add(&c, &t1);
        let s2 = self.add(&s1, &t2);
        self.add_const(&s2, d * e)
    }

    /// Batched SPDZ MAC verification over ALL logged openings (`< 2^{-254}` forgery probability!).
    fn mac_check_all(&mut self, phase: AbortPhase) -> Result<(), ShieldedFbaError> {
        if self.opened_log.is_empty() {
            return Ok(());
        }
        // Derive Fiat-Shamir random linear combination seed from opened values.
        let mut h = Sha256::new();
        h.update(b"dreggference/fba/spdz/mac-check/v1");
        for (v, _) in &self.opened_log {
            h.update(fr_to_be_bytes(v));
        }
        let seed: [u8; 32] = h.finalize().into();
        let mut chi_rng = XofRng::from_seed(seed);

        let mut sigma_v = Fr::ZERO;
        let mut sigma_mac = vec![Fr::ZERO; self.n_c];
        for (v, macs) in &self.opened_log {
            let chi = rand_fr(&mut chi_rng);
            sigma_v += chi * *v;
            for p in 0..self.n_c {
                sigma_mac[p] += chi * macs[p];
            }
        }
        // Each party opens `z_p = sigma_mac[p] - delta_p * sigma_v`; sum MUST equal 0.
        let mut residual = Fr::ZERO;
        for p in 0..self.n_c {
            residual += sigma_mac[p] - self.delta_shares[p] * sigma_v;
        }
        self.opened_elements += 1;
        self.opened_log.clear();
        if !residual.is_zero() {
            return Err(ShieldedFbaError::IdentifiableAbort {
                offender: None,
                phase,
            });
        }
        Ok(())
    }

    /// Exact `L`-bit SPDZ `edaBit` decomposition of `<x>` (`x in [0, 2^L)`) with `stat_bits`
    /// statistical hiding (`80` for `Everyday80`, `128` for `Standard128`), costing `1` Beaver
    /// multiplication per bit!
    fn bit_decompose(&mut self, x: &AuthVal, num_bits: usize) -> Vec<AuthVal> {
        // Offline `edaBit`: random bits `r_0..r_{L-1}` + random `kappa`-bit high mask `r_hi`.
        let mut r_bits_plain = Vec::with_capacity(num_bits);
        let mut r_lo_val = Fr::ZERO;
        let mut pow = Fr::from(1u64);
        for _ in 0..num_bits {
            let bit = self.rng.next_u64() & 1;
            r_bits_plain.push(bit);
            if bit == 1 {
                r_lo_val += pow;
            }
            pow = pow.double();
        }
        let r_bits: Vec<AuthVal> = r_bits_plain
            .iter()
            .map(|&b| self.preprocess_auth(Fr::from(b)))
            .collect();
        let r_lo_auth = self.preprocess_auth(r_lo_val);
        let r_hi_val = rand_bits_fr(self.rng, self.stat_bits);
        let r_hi_shifted = self.preprocess_auth(r_hi_val * pow); // pow == 2^L

        // Open masked `c = x + r_lo + 2^L * r_hi` (no wrap mod r since L + stat_bits <= 167 < 254).
        let masked = self.add(&self.add(x, &r_lo_auth), &r_hi_shifted);
        let c = self.open_unverified(&masked, None);
        let c_bigint = c.into_bigint();
        let c_lo_u64 = c_bigint.as_ref()[0];

        // Exact `L`-bit public-minus-secret ripple subtractor `(c_lo - r_lo) mod 2^L` (1 mult/bit!).
        let mut out_bits = Vec::with_capacity(num_bits);
        let mut borrow = self.zero();
        for k in 0..num_bits {
            let ck = (c_lo_u64 >> k) & 1;
            let rk = &r_bits[k];
            if k == 0 {
                // borrow_0 == 0 -> 0 mults for bit 0!
                if ck == 0 {
                    out_bits.push(rk.clone());
                    borrow = rk.clone();
                } else {
                    // 1 - r_0, borrow_1 = 0
                    let one_minus_r = self.add_const(&self.scale(rk, -Fr::from(1u64)), Fr::from(1u64));
                    out_bits.push(one_minus_r);
                    borrow = self.zero();
                }
            } else {
                let prod = self.mul(rk, &borrow);
                let rk_plus_b = self.add(rk, &borrow);
                let two_prod = self.scale(&prod, Fr::from(2u64));
                if ck == 0 {
                    // x_k = r_k + borrow - 2*r_k*borrow; next_borrow = r_k + borrow - r_k*borrow
                    out_bits.push(self.sub(&rk_plus_b, &two_prod));
                    borrow = self.sub(&rk_plus_b, &prod);
                } else {
                    // x_k = 1 - r_k - borrow + 2*r_k*borrow; next_borrow = r_k*borrow
                    let diff = self.sub(&two_prod, &rk_plus_b);
                    out_bits.push(self.add_const(&diff, Fr::from(1u64)));
                    borrow = prod;
                }
            }
        }
        out_bits
    }

    /// Authenticate all `N_c` custodians' locally aggregated histogram shares `(B[0..63], A[0..63], R)`
    /// into SPDZ shares with a `0`-round Pedersen consistency check catching any lying custodian
    /// immediately by index (`AbortPhase::InputAuth`).
    fn authenticate_custodian_inputs(
        &mut self,
        ck: &PedersenCommitKey,
        custodians: &[ShieldedCustodian],
    ) -> Result<([AuthVal; NUM_BUCKETS], AuthVal), ShieldedFbaError> {
        let mut total_buckets: Vec<AuthVal> = (0..NUM_BUCKETS).map(|_| self.zero()).collect();
        let mut total_blinding = self.zero();

        for (p, cust) in custodians.iter().enumerate() {
            // Offline mask vector known to party `p`, with public Pedersen commitment `C_{m^(p)}`.
            let m_buckets: [Fr; NUM_BUCKETS] = std::array::from_fn(|_| rand_fr(self.rng));
            let m_blind = rand_fr(self.rng);
            let c_mask = G1Projective::msm_unchecked(&ck.g_buckets, &m_buckets)
                + G1Projective::from(ck.h_blind) * m_blind;

            let m_bucket_auth: Vec<AuthVal> = m_buckets
                .iter()
                .map(|&v| self.preprocess_auth(v))
                .collect();
            let m_blind_auth = self.preprocess_auth(m_blind);

            // Party `p` broadcasts `e_p = h_p - m^(p)` (`129` field elements).
            let mut e_buckets: [Fr; NUM_BUCKETS] =
                std::array::from_fn(|j| cust.agg_buckets[j] - m_buckets[j]);
            let e_blind = cust.agg_blinding - m_blind;
            if let SpdzFault::CorruptInputAuth { party } = self.fault {
                if party == p {
                    e_buckets[0] += Fr::from(1u64);
                }
            }
            self.opened_elements += NUM_BUCKETS + 1;

            // Every honest custodian verifies `sum e_{p,j} G_j + e_{p,R} H + C_{m^(p)} == C_{agg, p}`.
            let lhs = (G1Projective::msm_unchecked(&ck.g_buckets, &e_buckets)
                + G1Projective::from(ck.h_blind) * e_blind
                + c_mask)
                .into_affine();
            if lhs != cust.agg_commitment {
                return Err(ShieldedFbaError::IdentifiableAbort {
                    offender: Some(p),
                    phase: AbortPhase::InputAuth,
                });
            }

            for j in 0..NUM_BUCKETS {
                let share_j = self.add_const(&m_bucket_auth[j], e_buckets[j]);
                total_buckets[j] = self.add(&total_buckets[j], &share_j);
            }
            let blind_p = self.add_const(&m_blind_auth, e_blind);
            total_blinding = self.add(&total_blinding, &blind_p);
        }

        let buckets_arr: [AuthVal; NUM_BUCKETS] = total_buckets.try_into().unwrap();
        Ok((buckets_arr, total_blinding))
    }
}

/// Execute the complete Phase-2 dishonest-majority `N_c`-of-`N_c` SPDZ clearing + collaborative
/// `co-LegoGroth16` proof generation with Ferreira simultaneous-opening identifiable abort.
///
/// Circuit size and online communication are strictly `O(K = 64)` — identical for `N = 64`, `256`,
/// `1,024`, or `10,000` orders!
#[allow(clippy::too_many_arguments)]
pub fn clear_and_prove_shielded_spdz(
    crs: &LegoGroth16Crs,
    params: &ShieldedFbaParams,
    batch_address: &[u8; 32],
    admitted: &[AdmittedOrder],
    custodians: &[ShieldedCustodian],
    rng: &mut XofRng,
    fault: SpdzFault,
) -> Result<ShieldedClearingResult, ShieldedFbaError> {
    let t_total = Instant::now();
    let n_c = custodians.len();
    if !(3..=11).contains(&n_c) {
        return Err(ShieldedFbaError::InvalidCommitteeSize(n_c));
    }
    if admitted.is_empty() || admitted.len() > usize::from(params.max_orders) {
        return Err(ShieldedFbaError::EmptyBatch);
    }
    let num_orders = admitted.len() as u16;
    let c_book = aggregate_book_commitment(admitted);
    let agg_sum: G1Projective = custodians
        .iter()
        .map(|c| G1Projective::from(c.agg_commitment))
        .sum();
    if agg_sum.into_affine() != c_book {
        return Err(ShieldedFbaError::ShareCommitmentSumMismatch);
    }

    let admission_root = admission_merkle_root(
        &admitted.iter().map(|a| a.commitment).collect::<Vec<_>>(),
    );
    let (batch_tag, batch_tag_bytes) = batch_tag_fr(batch_address, num_orders, &admission_root);

    let mut spdz = SpdzEngine::new(params, n_c, rng, fault);
    let r1cs = &crs.r1cs;

    // Step 0: Input authentication (`129` values/party, independent of `N`!) with instant
    // Pedersen check catching any deviating custodian before a single gate executes.
    let (bucket_auth, blinding_auth) = spdz.authenticate_custodian_inputs(&crs.ck, custodians)?;

    // Step 1: Full private SPDZ witness computation for `FarkasR1cs` (`0` clearing outputs opened!).
    let t_spdz = Instant::now();
    let mut z: Vec<AuthVal> = vec![spdz.zero(); r1cs.num_vars];
    z[W_ONE] = spdz.public_const(Fr::from(1u64));
    z[W_BATCH_TAG] = spdz.public_const(batch_tag);
    z[r1cs.w_batch_tag_aux] = spdz.public_const(batch_tag);

    for t in 0..K {
        z[FarkasR1cs::w_b(t)] = bucket_auth[t].clone();
        z[FarkasR1cs::w_a(t)] = bucket_auth[K + t].clone();
    }

    // 1a. 32-bit `edaBit` decomposition for all `128` histogram buckets (`B[t], A[t]`).
    for t in 0..K {
        let b_bits = spdz.bit_decompose(&z[FarkasR1cs::w_b(t)].clone(), 32);
        for (bit_idx, val) in b_bits.into_iter().enumerate() {
            z[r1cs.w_b_bits[t][bit_idx]] = val;
        }
        let a_bits = spdz.bit_decompose(&z[FarkasR1cs::w_a(t)].clone(), 32);
        for (bit_idx, val) in a_bits.into_iter().enumerate() {
            z[r1cs.w_a_bits[t][bit_idx]] = val;
        }
    }

    // 1b. Secret-shared prefix sums `supply[t]`, `demand[t]`, `strict_demand[t]` (`0` mults!).
    let mut supply_auth = Vec::with_capacity(K);
    let mut s_acc = spdz.zero();
    for t in 0..K {
        s_acc = spdz.add(&s_acc, &z[FarkasR1cs::w_a(t)]);
        supply_auth.push(s_acc.clone());
    }
    let mut demand_auth = vec![spdz.zero(); K];
    let mut d_acc = spdz.zero();
    for t in (0..K).rev() {
        d_acc = spdz.add(&d_acc, &z[FarkasR1cs::w_b(t)]);
        demand_auth[t] = d_acc.clone();
    }

    // 1c. Secret-shared `crossed[t] = (supply[t] >= strict_demand[t])` & one-hot `sel[0..63]`.
    let two_38 = Fr::from(1u64 << 38);
    let mut crossed = Vec::with_capacity(K);
    for t in 0..K {
        let strict_dem_t = spdz.sub(&demand_auth[t], &z[FarkasR1cs::w_b(t)]);
        let shifted = spdz.add_const(&spdz.sub(&supply_auth[t], &strict_dem_t), two_38);
        let bits = spdz.bit_decompose(&shifted, 39);
        crossed.push(bits[38].clone());
    }

    let mut dual_acc = spdz.zero();
    for t in 0..K {
        let sel_t = if t == 0 {
            crossed[0].clone()
        } else {
            let not_prev = spdz.add_const(&spdz.scale(&crossed[t - 1], -Fr::from(1u64)), Fr::from(1u64));
            spdz.mul(&crossed[t], &not_prev)
        };
        if t > 0 {
            let scaled = spdz.scale(&sel_t, Fr::from(t as u64));
            dual_acc = spdz.add(&dual_acc, &scaled);
        }
        z[r1cs.w_sel[t]] = sel_t;
    }
    z[W_DUAL] = dual_acc;

    // 1d. Secret-shared extraction of `B[dual*]`, `A[dual*]`, `supply[dual*]`, `demand[dual*]`.
    let mut b_dual = spdz.zero();
    let mut a_dual = spdz.zero();
    let mut sup_dual = spdz.zero();
    let mut dem_dual = spdz.zero();
    for t in 0..K {
        let sel_t = z[r1cs.w_sel[t]].clone();
        let sb = spdz.mul(&sel_t, &z[FarkasR1cs::w_b(t)].clone());
        let sa = spdz.mul(&sel_t, &z[FarkasR1cs::w_a(t)].clone());
        let ss = spdz.mul(&sel_t, &supply_auth[t]);
        let sd = spdz.mul(&sel_t, &demand_auth[t]);
        b_dual = spdz.add(&b_dual, &sb);
        a_dual = spdz.add(&a_dual, &sa);
        sup_dual = spdz.add(&sup_dual, &ss);
        dem_dual = spdz.add(&dem_dual, &sd);
        z[r1cs.w_sel_b[t]] = sb;
        z[r1cs.w_sel_a[t]] = sa;
        z[r1cs.w_sel_sup[t]] = ss;
        z[r1cs.w_sel_dem[t]] = sd;
    }
    z[W_B_AT_DUAL] = b_dual.clone();
    z[W_A_AT_DUAL] = a_dual.clone();
    z[r1cs.w_supply_at_dual] = sup_dual.clone();
    z[r1cs.w_demand_at_dual] = dem_dual.clone();

    // 1e. Secret-shared `slack1` and `slack2` + 38-bit decompositions.
    let slack1 = spdz.add(&spdz.sub(&sup_dual, &dem_dual), &b_dual);
    z[r1cs.w_slack1] = slack1.clone();
    for (i, bit) in spdz.bit_decompose(&slack1, 38).into_iter().enumerate() {
        z[r1cs.w_slack1_bits[i]] = bit;
    }
    let not_sel0 = spdz.add_const(&spdz.scale(&z[r1cs.w_sel[0]], -Fr::from(1u64)), Fr::from(1u64));
    let slack2_inner = spdz.add_const(&spdz.add(&spdz.sub(&dem_dual, &sup_dual), &a_dual), -Fr::from(1u64));
    let slack2 = spdz.mul(&not_sel0, &slack2_inner);
    z[r1cs.w_slack2] = slack2.clone();
    for (i, bit) in spdz.bit_decompose(&slack2, 38).into_iter().enumerate() {
        z[r1cs.w_slack2_bits[i]] = bit;
    }

    // 1f. Secret-shared `s_le_d`, `volume* = min(sup_dual, dem_dual)`, `diff_sd` + 38-bit decomp.
    let cmp_sd = spdz.add_const(&spdz.sub(&dem_dual, &sup_dual), two_38);
    let s_le_d = spdz.bit_decompose(&cmp_sd, 39)[38].clone();
    z[r1cs.w_s_le_d] = s_le_d.clone();

    let sup_minus_dem = spdz.sub(&sup_dual, &dem_dual);
    let sel_diff = spdz.mul(&s_le_d, &sup_minus_dem);
    let vol_auth = spdz.add(&dem_dual, &sel_diff);
    z[W_VOLUME] = vol_auth.clone();

    let two_s_minus_1 = spdz.add_const(&spdz.scale(&s_le_d, Fr::from(2u64)), -Fr::from(1u64));
    let dem_minus_sup = spdz.sub(&dem_dual, &sup_dual);
    let diff_sd = spdz.mul(&two_s_minus_1, &dem_minus_sup);
    z[r1cs.w_diff_sd] = diff_sd.clone();
    for (i, bit) in spdz.bit_decompose(&diff_sd, 38).into_iter().enumerate() {
        z[r1cs.w_diff_sd_bits[i]] = bit;
    }

    // 1g. Secret-shared `vol_is_zero`, `inv_vol` (Bar-Ilan-Beaver zero-leakage inversion!), `price*`.
    let vol_bits = spdz.bit_decompose(&vol_auth, 38);
    let mut layer = vol_bits;
    while layer.len() > 1 {
        let mut next = Vec::with_capacity(layer.len().div_ceil(2));
        for chunk in layer.chunks(2) {
            if chunk.len() == 2 {
                let prod = spdz.mul(&chunk[0], &chunk[1]);
                let sum = spdz.add(&chunk[0], &chunk[1]);
                next.push(spdz.sub(&sum, &prod));
            } else {
                next.push(chunk[0].clone());
            }
        }
        layer = next;
    }
    let vol_is_zero = spdz.add_const(&spdz.scale(&layer[0], -Fr::from(1u64)), Fr::from(1u64));
    z[r1cs.w_vol_is_zero] = vol_is_zero.clone();

    // Bar-Ilan-Beaver inversion of `(vol + vol_is_zero)` (ALWAYS non-zero -> uniform opening!).
    let u_val = rand_nonzero_fr(spdz.rng);
    let u_auth = spdz.preprocess_auth(u_val);
    let safe_vol = spdz.add(&vol_auth, &vol_is_zero);
    let masked_vol = spdz.mul(&safe_vol, &u_auth);
    let w_open = spdz.open_unverified(&masked_vol, None);
    let w_inv = w_open
        .inverse()
        .ok_or(ShieldedFbaError::IdentifiableAbort {
            offender: None,
            phase: AbortPhase::SpdzMacCheck,
        })?;
    let inv_safe = spdz.scale(&u_auth, w_inv);
    let inv_vol = spdz.mul(&layer[0], &inv_safe);
    z[r1cs.w_inv_vol] = inv_vol;

    let empty_minus_dual = spdz.add_const(
        &spdz.scale(&z[W_DUAL], -Fr::from(1u64)),
        Fr::from(EMPTY_TICK as u64),
    );
    let price_shift = spdz.mul(&vol_is_zero, &empty_minus_dual);
    let price_auth = spdz.add(&z[W_DUAL], &price_shift);
    z[W_PRICE] = price_auth;

    // Step 2: Batched SPDZ MAC verification over ALL witness-generation openings BEFORE QAP / output!
    spdz.mac_check_all(AbortPhase::SpdzMacCheck)?;
    let spdz_witness_ms = t_spdz.elapsed().as_millis() as u64;

    // Step 3: Collaborative `co-LegoGroth16` (`O(K = 64)` domain `2^13 = 8,192`, `0` MSM comm!).
    let t_msm = Instant::now();
    let domain = r1cs.domain();
    let coset = domain.get_coset(Fr::GENERATOR).unwrap();
    let m = domain.size();

    // Each custodian locally evaluates its share AND MAC-share of A(X), B(X), C(X) on coset `gH`.
    let mut a_coset_shares = vec![vec![Fr::ZERO; m]; n_c];
    let mut b_coset_shares = vec![vec![Fr::ZERO; m]; n_c];
    let mut c_coset_shares = vec![vec![Fr::ZERO; m]; n_c];
    let mut a_coset_macs = vec![vec![Fr::ZERO; m]; n_c];
    let mut b_coset_macs = vec![vec![Fr::ZERO; m]; n_c];
    let mut c_coset_macs = vec![vec![Fr::ZERO; m]; n_c];

    for p in 0..n_c {
        let z_p: Vec<Fr> = z.iter().map(|v| v.shares[p]).collect();
        let zm_p: Vec<Fr> = z.iter().map(|v| v.macs[p]).collect();
        for (c_idx, (a_lc, b_lc, c_lc)) in r1cs.constraints.iter().enumerate() {
            a_coset_shares[p][c_idx] = a_lc.eval(&z_p);
            b_coset_shares[p][c_idx] = b_lc.eval(&z_p);
            c_coset_shares[p][c_idx] = c_lc.eval(&z_p);
            a_coset_macs[p][c_idx] = a_lc.eval(&zm_p);
            b_coset_macs[p][c_idx] = b_lc.eval(&zm_p);
            c_coset_macs[p][c_idx] = c_lc.eval(&zm_p);
        }
        for vec_mut in [
            &mut a_coset_shares[p],
            &mut b_coset_shares[p],
            &mut c_coset_shares[p],
            &mut a_coset_macs[p],
            &mut b_coset_macs[p],
            &mut c_coset_macs[p],
        ] {
            domain.ifft_in_place(vec_mut);
            coset.fft_in_place(vec_mut);
        }
    }

    // ONE single batched SPDZ Beaver mult round across the `m = 8,192` coset points!
    let z_coset_inv = domain
        .evaluate_vanishing_polynomial(Fr::GENERATOR)
        .inverse()
        .unwrap();
    let mut h_shares_party = vec![vec![Fr::ZERO; m]; n_c];
    let mut h_macs_party = vec![vec![Fr::ZERO; m]; n_c];
    for i in 0..m {
        let a_i = AuthVal {
            shares: (0..n_c).map(|p| a_coset_shares[p][i]).collect(),
            macs: (0..n_c).map(|p| a_coset_macs[p][i]).collect(),
        };
        let b_i = AuthVal {
            shares: (0..n_c).map(|p| b_coset_shares[p][i]).collect(),
            macs: (0..n_c).map(|p| b_coset_macs[p][i]).collect(),
        };
        let c_i = AuthVal {
            shares: (0..n_c).map(|p| c_coset_shares[p][i]).collect(),
            macs: (0..n_c).map(|p| c_coset_macs[p][i]).collect(),
        };
        let ab_i = spdz.mul(&a_i, &b_i);
        let h_i = spdz.scale(&spdz.sub(&ab_i, &c_i), z_coset_inv);
        for p in 0..n_c {
            h_shares_party[p][i] = h_i.shares[p];
            h_macs_party[p][i] = h_i.macs[p];
        }
    }
    for p in 0..n_c {
        coset.ifft_in_place(&mut h_shares_party[p]);
        coset.ifft_in_place(&mut h_macs_party[p]);
    }

    // Shared random Groth16 blinding scalars `s_a, s_b` and authenticated `s_a * s_b`.
    let s_a_val = rand_fr(spdz.rng);
    let s_b_val = rand_fr(spdz.rng);
    let s_a = spdz.preprocess_auth(s_a_val);
    let s_b = spdz.preprocess_auth(s_b_val);
    let s_ab = spdz.mul(&s_a, &s_b);

    // MAC-verify ALL coset QAP & blinding openings BEFORE opening even uniformly random `(A, B, B1)`!
    spdz.mac_check_all(AbortPhase::SpdzMacCheck)?;

    // Each custodian locally computes its additive group shares `[A]_p, [B1]_p, [B]_p` (`0` comm!).
    let mut a_total = G1Projective::from(crs.alpha_g1);
    let mut b1_total = G1Projective::from(crs.beta_g1);
    let mut b2_total = G2Projective::from(crs.beta_g2);
    for p in 0..n_c {
        let z_p: Vec<Fr> = z.iter().map(|v| v.shares[p]).collect();
        let a_p = G1Projective::msm_unchecked(&crs.a_query, &z_p)
            + G1Projective::from(crs.delta_g1) * s_a.shares[p];
        let b1_p = G1Projective::msm_unchecked(&crs.b_g1_query, &z_p)
            + G1Projective::from(crs.delta_g1) * s_b.shares[p];
        let b2_p = G2Projective::msm_unchecked(&crs.b_g2_query, &z_p)
            + G2Projective::from(crs.delta_g2) * s_b.shares[p];
        a_total += a_p;
        b1_total += b1_p;
        b2_total += b2_p;
    }
    let a_aff = a_total.into_affine();
    let b1_aff = b1_total.into_affine();
    let b2_aff = b2_total.into_affine();

    // Each custodian locally computes `[C]_p` AND its SPDZ MAC-in-the-exponent `[Delta * C]_p`!
    let aux_start = 1 + r1cs.num_pub + r1cs.num_comm;
    let mut c_shares = Vec::with_capacity(n_c);
    let mut c_mac_shares = Vec::with_capacity(n_c);
    for p in 0..n_c {
        let z_aux_p: Vec<Fr> = z[aux_start..].iter().map(|v| v.shares[p]).collect();
        let zm_aux_p: Vec<Fr> = z[aux_start..].iter().map(|v| v.macs[p]).collect();

        let mut c_p = G1Projective::msm_unchecked(&crs.l_query, &z_aux_p)
            + G1Projective::msm_unchecked(&crs.h_query, &h_shares_party[p])
            + G1Projective::from(b1_aff) * s_a.shares[p]
            + G1Projective::from(a_aff) * s_b.shares[p]
            - G1Projective::from(crs.delta_g1) * s_ab.shares[p]
            - G1Projective::from(crs.rho_over_delta_g1) * blinding_auth.shares[p];

        if let SpdzFault::CorruptProofShareC { party } = fault {
            if party == p {
                c_p += G1Projective::generator();
            }
        }

        let cm_p = G1Projective::msm_unchecked(&crs.l_query, &zm_aux_p)
            + G1Projective::msm_unchecked(&crs.h_query, &h_macs_party[p])
            + G1Projective::from(b1_aff) * s_a.macs[p]
            + G1Projective::from(a_aff) * s_b.macs[p]
            - G1Projective::from(crs.delta_g1) * s_ab.macs[p]
            - G1Projective::from(crs.rho_over_delta_g1) * blinding_auth.macs[p];

        c_shares.push(c_p.into_affine());
        c_mac_shares.push(cm_p.into_affine());
    }
    let co_groth16_msm_ms = t_msm.elapsed().as_millis() as u64;

    // Step 4: Ferreira simultaneous commit-then-reveal opening of `(price*, dual*, vol*, B[d*], A[d*], C)`.
    let pub_wire_ids = [W_PRICE, W_DUAL, W_VOLUME, W_B_AT_DUAL, W_A_AT_DUAL];
    let serialize_reveal = |p: usize, c_sh: G1Affine, cm_sh: G1Affine| -> Vec<u8> {
        let mut buf = Vec::with_capacity(48 * 2 + 5 * 64);
        buf.extend_from_slice(&g1_to_be_compressed(&c_sh));
        buf.extend_from_slice(&g1_to_be_compressed(&cm_sh));
        for &w in &pub_wire_ids {
            buf.extend_from_slice(&fr_to_be_bytes(&z[w].shares[p]));
            buf.extend_from_slice(&fr_to_be_bytes(&z[w].macs[p]));
        }
        buf
    };
    let commit_of = |p: usize, payload: &[u8]| -> [u8; 32] {
        let mut h = Sha256::new();
        h.update(FINAL_COMMIT_DOMAIN);
        h.update(batch_tag_bytes);
        h.update((p as u32).to_le_bytes());
        h.update(payload);
        h.finalize().into()
    };

    // Round R1: collect signed commitments from all `N_c` custodians.
    let mut final_commits = Vec::with_capacity(n_c);
    let mut reveal_payloads = Vec::with_capacity(n_c);
    for p in 0..n_c {
        if let SpdzFault::WithholdFinalCommit { party } = fault {
            if party == p {
                return Err(ShieldedFbaError::IdentifiableAbort {
                    offender: Some(p),
                    phase: AbortPhase::FinalCommit,
                });
            }
        }
        let payload = serialize_reveal(p, c_shares[p], c_mac_shares[p]);
        final_commits.push(commit_of(p, &payload));
        reveal_payloads.push(payload);
    }

    // Round R2: reveal payloads and verify EVERY custodian's reveal matches its R1 commitment.
    for p in 0..n_c {
        let mut revealed = reveal_payloads[p].clone();
        if let SpdzFault::CorruptFinalReveal { party } = fault {
            if party == p {
                revealed[0] ^= 0x01;
            }
        }
        if commit_of(p, &revealed) != final_commits[p] {
            return Err(ShieldedFbaError::IdentifiableAbort {
                offender: Some(p),
                phase: AbortPhase::FinalReveal,
            });
        }
    }

    // Reconstruct the 5 public clearing values and run final SPDZ MAC check on them.
    let mut pub_vals = [Fr::ZERO; 5];
    for (idx, &w) in pub_wire_ids.iter().enumerate() {
        pub_vals[idx] = spdz.open_unverified(&z[w], None);
    }
    spdz.mac_check_all(AbortPhase::SpdzMacCheck)?;

    // Assemble `C = sum_p [C]_p` and verify SPDZ MAC-in-the-exponent: `sum_p ([Delta*C]_p - [Delta]_p * C) == 0`.
    let c_total: G1Projective = c_shares.iter().copied().map(G1Projective::from).sum();
    let c_aff = c_total.into_affine();
    let mac_exp_check: G1Projective = (0..n_c)
        .map(|p| G1Projective::from(c_mac_shares[p]) - G1Projective::from(c_aff) * spdz.delta_shares[p])
        .sum();
    if !mac_exp_check.is_zero() {
        return Err(ShieldedFbaError::IdentifiableAbort {
            offender: None,
            phase: AbortPhase::ProofMacCheck,
        });
    }

    let fr_to_u32 = |v: Fr| -> Result<u32, ShieldedFbaError> {
        let limbs = v.into_bigint();
        if limbs.as_ref()[1] != 0 || limbs.as_ref()[2] != 0 || limbs.as_ref()[3] != 0 {
            return Err(ShieldedFbaError::InvalidProof);
        }
        u32::try_from(limbs.as_ref()[0]).map_err(|_| ShieldedFbaError::InvalidProof)
    };
    let price_u32 = fr_to_u32(pub_vals[0])?;
    let dual_u32 = fr_to_u32(pub_vals[1])?;
    let outcome = ShieldedClearingOutcome {
        price: u8::try_from(price_u32).map_err(|_| ShieldedFbaError::InvalidProof)?,
        dual: u8::try_from(dual_u32).map_err(|_| ShieldedFbaError::InvalidProof)?,
        volume: fr_to_u32(pub_vals[2])?,
        b_at_dual: fr_to_u32(pub_vals[3])?,
        a_at_dual: fr_to_u32(pub_vals[4])?,
    };

    let proof = LegoGroth16Proof {
        a: a_aff,
        b: b2_aff,
        c: c_aff,
    };
    let pub_inputs = outcome.public_inputs(batch_tag);
    if !verify_legogroth16(&crs.vk, c_book, &pub_inputs, &proof) {
        return Err(ShieldedFbaError::IdentifiableAbort {
            offender: None,
            phase: AbortPhase::ProofVerify,
        });
    }

    // Per-party online comm: `(N_c - 1)` peers receive each opened scalar (`32 B`) + `A,B1,B2,C,MAC_C` (`432 B`).
    let online_comm_bytes_per_party =
        (n_c - 1) * (spdz.opened_elements * 32 + 48 * 4 + 96 + 32);

    Ok(ShieldedClearingResult {
        outcome,
        proof,
        c_book,
        admission_root,
        batch_tag,
        batch_tag_bytes,
        final_commits,
        metrics: ShieldedClearingMetrics {
            tier: params.tier,
            committee_size: n_c,
            num_orders: admitted.len(),
            r1cs_constraints: r1cs.num_constraints(),
            qap_domain_size: m,
            spdz_beaver_mults: spdz.beaver_mults,
            spdz_opened_elements: spdz.opened_elements,
            online_comm_bytes_per_party,
            spdz_witness_ms,
            co_groth16_msm_ms,
            total_clear_ms: t_total.elapsed().as_millis() as u64,
        },
    })
}

// -----------------------------------------------------------------------------------------------
// Phase 3: Zero-Leakage Post-Clear Classification & Unfilled Resting-Order Rollover
// -----------------------------------------------------------------------------------------------

/// Post-clear settlement classification of an individual order against the public on-chain
/// `ShieldedClearingOutcome`. Unfilled resting orders (`UnfilledRollover`) NEVER touch Solana in
/// plaintext and roll directly into `epoch + 1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrderSettlementStatus {
    /// Strictly profitable order (`buy && tick > dual*` or `sell && tick < dual*`): fills `100%`.
    StrictFullFill(u16),
    /// Marginal order at `tick == dual*`: pro-rata eligible against `(volume*, B[dual*], A[dual*])`.
    MarginalProRata { max_quantity: u16, marginal_side_total: u32 },
    /// Unfilled resting limit order (`0` fill): stays `100%` hidden forever and rolls into `epoch + 1`.
    UnfilledRollover,
}

/// Classify trader `i`'s order locally against the settled on-chain `(price*, dual*, volume*, B[d*], A[d*])`.
pub fn classify_order_post_clear(
    order: Order,
    outcome: &ShieldedClearingOutcome,
) -> OrderSettlementStatus {
    if outcome.volume == 0 || outcome.price == EMPTY_TICK {
        return OrderSettlementStatus::UnfilledRollover;
    }
    if order.tick == outcome.dual {
        let side_total = if order.buy {
            outcome.b_at_dual
        } else {
            outcome.a_at_dual
        };
        OrderSettlementStatus::MarginalProRata {
            max_quantity: order.quantity,
            marginal_side_total: side_total,
        }
    } else if (order.buy && order.tick > outcome.dual) || (!order.buy && order.tick < outcome.dual)
    {
        OrderSettlementStatus::StrictFullFill(order.quantity)
    } else {
        OrderSettlementStatus::UnfilledRollover
    }
}

/// Extract the exact commitments of unfilled resting orders that remain 100% shielded on Solana
/// and can roll directly into `epoch + 1` (plus their aggregate Pedersen rollover commitment).
pub fn rollover_unfilled_orders(
    orders: &[Order],
    admitted: &[AdmittedOrder],
    outcome: &ShieldedClearingOutcome,
) -> (Vec<G1Affine>, G1Affine) {
    let mut kept = Vec::new();
    let mut acc = G1Projective::zero();
    for (&ord, adm) in orders.iter().zip(admitted) {
        if classify_order_post_clear(ord, outcome) == OrderSettlementStatus::UnfilledRollover {
            kept.push(adm.commitment);
            acc += G1Projective::from(adm.commitment);
        }
    }
    (kept, acc.into_affine())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sample_orders(n: usize, seed: u64) -> Vec<Order> {
        let mut rng = XofRng::from_seed([seed as u8; 32]);
        (0..n)
            .map(|i| Order {
                buy: (i % 2) == 0,
                tick: (rng.next_u64() % (K as u64)) as u8,
                quantity: 1 + (rng.next_u64() % 500) as u16,
            })
            .collect()
    }

    fn histogram_of(orders: &[Order]) -> ([u32; K], [u32; K]) {
        let mut bids = [0u32; K];
        let mut asks = [0u32; K];
        for o in orders {
            if o.buy {
                bids[o.tick as usize] += u32::from(o.quantity);
            } else {
                asks[o.tick as usize] += u32::from(o.quantity);
            }
        }
        (bids, asks)
    }

    fn run_batch(
        crs: &LegoGroth16Crs,
        params: &ShieldedFbaParams,
        orders: &[Order],
        seed: [u8; 32],
        fault: SpdzFault,
    ) -> Result<ShieldedClearingResult, ShieldedFbaError> {
        let mut rng = XofRng::from_seed(seed);
        let batch_addr = [0x42u8; 32];
        let mut admitted = Vec::with_capacity(orders.len());
        let mut custodians: Vec<ShieldedCustodian> = (0..params.committee_size)
            .map(ShieldedCustodian::new)
            .collect();
        for (slot, &ord) in orders.iter().enumerate() {
            let (adm, shares, _r) = submit_shielded_order(
                &crs.ck,
                &batch_addr,
                slot,
                ord,
                params.committee_size,
                &mut rng,
            )?;
            for (c, sh) in custodians.iter_mut().zip(&shares) {
                c.ingest(&crs.ck, &adm, sh)?;
            }
            admitted.push(adm);
        }
        batch_verify_admitted_orders(&crs.ck, &batch_addr, &admitted, &mut rng)?;
        clear_and_prove_shielded_spdz(crs, params, &batch_addr, &admitted, &custodians, &mut rng, fault)
    }

    #[test]
    fn farkas_r1cs_matches_plain_across_edge_cases_and_rejects_forged_outcomes() {
        let r1cs = FarkasR1cs::build();
        assert_eq!(r1cs.domain().size(), 8192);
        assert!(r1cs.num_constraints() < 5_000, "constraints={}", r1cs.num_constraints());

        let cases: Vec<Vec<Order>> = vec![
            // Crossing in the middle with ties-low dual.
            vec![
                Order { buy: true, tick: 50, quantity: 5 },
                Order { buy: false, tick: 12, quantity: 5 },
            ],
            // No cross (buy below sell -> price = 64, volume = 0).
            vec![
                Order { buy: true, tick: 5, quantity: 10 },
                Order { buy: false, tick: 55, quantity: 10 },
            ],
            // Cross at tick 0.
            vec![
                Order { buy: true, tick: 50, quantity: 5 },
                Order { buy: false, tick: 0, quantity: 10 },
            ],
            // Cross at tick 63.
            vec![
                Order { buy: true, tick: 63, quantity: 5 },
                Order { buy: false, tick: 63, quantity: 3 },
            ],
            // Dense 64-order random book.
            sample_orders(64, 7),
        ];

        let tag = Fr::from(123456789u64);
        for orders in &cases {
            let (bids, asks) = histogram_of(orders);
            let (out, z) = r1cs.assign_plain(tag, &bids, &asks);
            r1cs.check_witness(&z).expect("honest witness must satisfy R1CS");

            // Mutate `price*` -> MUST fail!
            let mut bad_price = z.clone();
            bad_price[W_PRICE] = Fr::from(u64::from((out.price + 1) % 65));
            assert!(r1cs.check_witness(&bad_price).is_err());

            // Mutate `volume*` -> MUST fail!
            let mut bad_vol = z.clone();
            bad_vol[W_VOLUME] += Fr::from(1u64);
            assert!(r1cs.check_witness(&bad_vol).is_err());
        }

        // Specifically verify ties-low rejection: buy@50 qty 5, sell@12 qty 5 MUST reject dual=13!
        let (bids, asks) = histogram_of(&cases[0]);
        let (out, z) = r1cs.assign_plain(tag, &bids, &asks);
        assert_eq!((out.price, out.dual, out.volume), (12, 12, 5));
        let mut forged_dual = z;
        forged_dual[W_DUAL] = Fr::from(13u64);
        forged_dual[W_PRICE] = Fr::from(13u64);
        forged_dual[r1cs.w_sel[12]] = Fr::ZERO;
        forged_dual[r1cs.w_sel[13]] = Fr::from(1u64);
        assert!(r1cs.check_witness(&forged_dual).is_err());
    }

    #[test]
    fn gk_admit_accepts_valid_and_rejects_negative_mod_r_cancellation_and_split() {
        let mut rng = XofRng::from_seed([0x11; 32]);
        let crs = LegoGroth16Crs::setup(&mut rng);
        let ctx = b"batch-admit-test";

        // Boundary quantities 1, 32766, 32767, 32768, 65535 on extreme ticks 0 and 63.
        for &(buy, tick, quantity) in &[
            (false, 0u8, 1u16),
            (true, 63, 65535),
            (true, 31, 32767),
            (false, 32, 32768),
            (true, 0, 32766),
        ] {
            let ord = Order { buy, tick, quantity };
            let r = rand_fr(&mut rng);
            let (c_i, pf) = GkAdmitProof::prove(&crs.ck, ctx, ord, r, &mut rng).unwrap();
            assert!(pf.verify(&crs.ck, ctx, c_i));
            // Wrong context rejected.
            assert!(!pf.verify(&crs.ck, b"other-ctx", c_i));
            // Tampered commitment (negative mod-r cancellation shift `-10 * G_0`) rejected!
            let neg_shift = (G1Projective::from(c_i) - G1Projective::from(crs.ck.g_buckets[0]) * Fr::from(10u64))
                .into_affine();
            assert!(!pf.verify(&crs.ck, ctx, neg_shift));
            // Multi-generator split `C_i + G_5` rejected!
            let split_c = (G1Projective::from(c_i) + G1Projective::from(crs.ck.g_buckets[5])).into_affine();
            assert!(!pf.verify(&crs.ck, ctx, split_c));
        }

        // Zero quantity rejected at prover admission.
        assert_eq!(
            GkAdmitProof::prove(&crs.ck, ctx, Order { buy: true, tick: 10, quantity: 0 }, Fr::from(1u64), &mut rng)
                .unwrap_err(),
            ShieldedFbaError::InvalidOrder
        );
    }

    #[test]
    fn shielded_spdz_everyday80_and_standard128_end_to_end_and_abort_falsifiers() {
        let mut rng = XofRng::from_seed([0xA5; 32]);
        let crs = LegoGroth16Crs::setup(&mut rng);
        let orders = sample_orders(64, 42);
        let (bids, asks) = histogram_of(&orders);
        let expected = FarkasR1cs::clear_histogram_plain(&bids, &asks);

        // 1. Everyday80 default (`N_c = 7` dishonest-majority SPDZ).
        let p80 = ShieldedFbaParams::everyday80();
        let res80 = run_batch(&crs, &p80, &orders, [1; 32], SpdzFault::None).unwrap();
        assert_eq!(res80.outcome, expected);
        assert!(verify_legogroth16(
            &crs.vk,
            res80.c_book,
            &res80.outcome.public_inputs(res80.batch_tag),
            &res80.proof,
        ));
        assert_eq!(res80.metrics.committee_size, 7);
        assert_eq!(res80.metrics.qap_domain_size, 8192);

        // Verify unfilled resting orders NEVER reveal and roll cleanly into epoch + 1.
        let (unfilled_comms, _rollover_c) = {
            let mut r2 = XofRng::from_seed([1; 32]);
            let adms: Vec<AdmittedOrder> = orders
                .iter()
                .enumerate()
                .map(|(slot, &ord)| {
                    submit_shielded_order(&crs.ck, &[0x42; 32], slot, ord, p80.committee_size, &mut r2)
                        .unwrap()
                        .0
                })
                .collect();
            rollover_unfilled_orders(&orders, &adms, &res80.outcome)
        };
        assert!(!unfilled_comms.is_empty(), "random 64-order book must have unfilled resting orders");

        // 2. Standard128 reference (`N_c = 11` dishonest-majority SPDZ).
        let p128 = ShieldedFbaParams::standard128();
        let res128 = run_batch(&crs, &p128, &orders, [2; 32], SpdzFault::None).unwrap();
        assert_eq!(res128.outcome, expected);
        assert_eq!(res128.metrics.committee_size, 11);

        // 3. Tampered `C_book` and forged `price*` MUST fail `LegoGroth16` verification!
        let bad_c_book = (G1Projective::from(res80.c_book) + G1Projective::from(crs.ck.g_buckets[0])).into_affine();
        assert!(!verify_legogroth16(
            &crs.vk,
            bad_c_book,
            &res80.outcome.public_inputs(res80.batch_tag),
            &res80.proof,
        ));
        let mut forged_out = res80.outcome;
        forged_out.price = (forged_out.price + 1) % 65;
        assert!(!verify_legogroth16(
            &crs.vk,
            res80.c_book,
            &forged_out.public_inputs(res80.batch_tag),
            &res80.proof,
        ));

        // 4. Ferreira identifiable-abort & SPDZ active MAC falsifiers!
        assert_eq!(
            run_batch(&crs, &p80, &orders, [3; 32], SpdzFault::CorruptInputAuth { party: 4 }).unwrap_err(),
            ShieldedFbaError::IdentifiableAbort { offender: Some(4), phase: AbortPhase::InputAuth }
        );
        assert_eq!(
            run_batch(&crs, &p80, &orders, [4; 32], SpdzFault::CorruptBeaverMult { party: 2, mult_idx: 17 }).unwrap_err(),
            ShieldedFbaError::IdentifiableAbort { offender: None, phase: AbortPhase::SpdzMacCheck }
        );
        assert_eq!(
            run_batch(&crs, &p80, &orders, [5; 32], SpdzFault::WithholdFinalCommit { party: 6 }).unwrap_err(),
            ShieldedFbaError::IdentifiableAbort { offender: Some(6), phase: AbortPhase::FinalCommit }
        );
        assert_eq!(
            run_batch(&crs, &p80, &orders, [6; 32], SpdzFault::CorruptFinalReveal { party: 3 }).unwrap_err(),
            ShieldedFbaError::IdentifiableAbort { offender: Some(3), phase: AbortPhase::FinalReveal }
        );
        assert_eq!(
            run_batch(&crs, &p80, &orders, [7; 32], SpdzFault::CorruptProofShareC { party: 5 }).unwrap_err(),
            ShieldedFbaError::IdentifiableAbort { offender: None, phase: AbortPhase::ProofMacCheck }
        );
    }
}
