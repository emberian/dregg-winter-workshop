//! 3-Choice Cuckoo Ternary `Ring71` Batched Laconic Registration-Based Encryption (`DRGBLE1`)
//! & Hiding Zero-Knowledge Off-Chain DA Escrow (`96 B` On-Chain Anchor).
//!
//! # Architecture & Cryptographic Properties
//!
//! 1. **Zero PKG, Zero Committee, Zero Sender Directory Query:**
//!    - Users independently generate plain normal-form Module-LWE keypairs
//!      `pk_id = B * s_id + e_pk (mod p61)` over `Ring71 = Z_{p61}[X] / Phi_71(X)` (`deg = 70`).
//!    - A deterministic transparent 3-choice Cuckoo curator maps each identity `id` to three
//!      distinct candidate leaf slots `{h_0(id), h_1(id), h_2(id)} ⊂ [0, 3^L)` with transactional
//!      kick rollback, witnesses at earlier roots ([`CuckooBleCurator::witness_for_at_root`]),
//!      and a 384-bit identity tag (128 bits against a quantum collision search).
//!    - Senders hold ONLY `(crs_seed, root_y)` and encrypt air-gapped to any registered `id` along
//!      all three candidate paths with independent per-path Module-LWE secrets.
//! 2. **Hiding Zero-Knowledge Proof-Intermediated Off-Chain DA Escrow (`96 B` On-Chain Anchor):**
//!    - [`DaIntermediatedBleEscrow`] binds `k_note` inside a Module-LWE hiding, Module-SIS binding
//!      `Ring71` note commitment `cm_note_ring = A_note_k * k_bits + A_note_r * r_note (mod p61)`
//!      hashed into the `48 B` `anchor.note_commit`, commits the serialized ciphertext to a `48 B`
//!      `da_root` (`96 B` [`OnChainBleAnchor`]), and proves in **zero knowledge** via
//!      `Phi71LnpLiteZk` (`LNP-Lite`) that **all 3 ciphertext paths** encrypt the **exact `k_note`**
//!      opening `cm_note_ring` with short encryption coins — zero unblinded secret projections!

use std::collections::BTreeMap;
use std::sync::{Arc, OnceLock};

use dsig_field::fp::{Fp, P};
use dsig_field::keccak::TurboShake256;
use dsig_field::rng::XofRng;
use dsig_field::transcript::{Transcript, WordChannel};
use dsig_lattice_pcs::lnp_lite::{
    LnpLiteCrs, LnpLiteProof, LnpLiteShape, LnpSegment, LnpStatement, prove_lnp_lite,
    verify_lnp_lite,
};
use dsig_lattice_pcs::mlwe_hiding::mlwe_hiding_min_blinders;
use dsig_lattice_pcs::ring71::{
    DEG71, RING71_WIRE_BYTES, Ring71Acc, Ring71Coeff, Ring71Ntt, SecurityTier, centered_fp,
    decompose_balanced71, dot71_acc, fp_from_signed, sample_uniform71, sis_rank_ring71_for_tier,
};

use crate::lwe_estimator::{
    core_svp_quantum_bits, estimate_lwe_usvp_bkz_blocksize, uniform_lwe_sigma, zeroize_bytes,
    zeroize_rings,
};

/// RFC 9861 `TurboSHAKE256` domain separator byte.
const TURBOSHAKE_DOMAIN: u8 = 0x1F;

/// Fixed ternary arity (proven globally optimal for `bleTreeCols` in `CuckooModuleBleRbe.lean`).
pub const TERNARY_ARITY: usize = 3;

/// Number of Cuckoo candidate slots per identity (`3`-choice Cuckoo hashing -> `> 90%` load factor).
pub const CUCKOO_CHOICES: usize = 3;

/// Maximum deterministic Cuckoo eviction kicks per registration before returning `TableFull`.
pub const MAX_CUCKOO_KICKS: usize = 512;

/// Maximum supported ternary tree depth (`3^12 = 531,441` addressable leaf slots).
pub const MAX_TREE_DEPTH: usize = 12;

/// Approximate internal gadget shift `drop_bits = 36` (`G_int = 2^36 * I_kappa`, `d_int = 1`).
pub const APPROX_INT_DROP_BITS: u32 = 36;

/// Worst-case centered remainder `|rem| <= 2^(drop_bits - 1) = 2^35` for `APPROX_INT_DROP_BITS = 36`.
pub const APPROX_INT_REM_BOUND: u64 = 1u64 << (APPROX_INT_DROP_BITS - 1);

/// Exact worst-case rounded digit magnitude `ceil(((P - 1)/2) / 2^36) = 16_646_144 < 2^24`.
pub const APPROX_INT_DIGIT_BOUND: u64 = (((P - 1) / 2) + APPROX_INT_REM_BOUND) >> APPROX_INT_DROP_BITS;

/// Exact leaf public-key gadget bit-width (`21` bits -> `3` balanced digits cover `p61`).
pub const LEAF_PK_DIGIT_BITS: u32 = 21;
pub const LEAF_PK_DIGITS: usize = 3;
pub const LEAF_PK_DIGIT_BOUND: u64 = 1u64 << (LEAF_PK_DIGIT_BITS - 1);

/// Exact leaf identity-tag gadget bit-width (`11` bits -> `6` balanced digits cover `p61`).
pub const LEAF_TAG_DIGIT_BITS: u32 = 11;
pub const LEAF_TAG_DIGITS: usize = 6;
pub const LEAF_TAG_DIGIT_BOUND: u64 = 1u64 << (LEAF_TAG_DIGIT_BITS - 1);

/// Worst-case `Ring71` power-basis multiplication infinity expansion factor (`2 * 70 = 140`).
pub const RING71_INF_EXPANSION: u128 = (2 * DEG71) as u128;

/// Strict deterministic 4-bit nibble decoding radius `floor(p61 / 32) - 1`.
pub const NIBBLE4_DECODE_RADIUS: u128 = (P / 32 - 1) as u128;

/// On-chain anchor byte width (`note_commit[48] || da_root[48] = 96 B`).
pub const ON_CHAIN_BLE_ANCHOR_BYTES: usize = 96;

/// Wire magic header for serialized `DRGBLE1` ciphertexts.
pub const DRGBLE1_MAGIC: [u8; 8] = *b"DRGBLE1\0";

/// DA erasure/Merkle chunk size in bytes.
pub const DA_CHUNK_BYTES: usize = 256;

/// Identity tag digest byte width (`48 B` = `384` bits).
pub const BLE_TAG_DIGEST_BYTES: usize = 48;

/// Maximum serialized `DRGBLE1` ciphertext header bytes:
/// `magic(8) + tier(1) + depth(1) + kappa(2) + root_digest(32) + tag_digest(48) = 92 B`.
pub const BLE_CT_HEADER_BYTES: usize = 8 + 1 + 1 + 2 + 32 + BLE_TAG_DIGEST_BYTES;

/// Default hiding-ZK-compatible smudging bound `2^14 = 16,384` (`4,096×` wider than `eta = 4`
/// while retaining `k_bits <= 22` single-ring `Phi71LnpLiteZk` extraction through `L = 12`).
pub const BLE_DEFAULT_SMUDGE_BOUND: i64 = 1i64 << 14;

/// Errors returned by `DRGBLE1` setup, Cuckoo registration, encryption, decryption, or DA escrow.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BleError {
    InvalidParams,
    Entropy,
    SecurityGateFailed {
        keygen_beta: usize,
        enc_beta: usize,
        leaf_beta: usize,
        min_beta: usize,
    },
    SisGateFailed {
        required_kappa: usize,
        kappa: usize,
    },
    NoiseBudgetExceeded {
        worst_case_noise: u128,
        limit: u128,
    },
    AlreadyRegistered,
    NotRegistered,
    UnknownRootVersion,
    TableFull {
        kicks: usize,
    },
    MalformedKey,
    InvalidWitness,
    MalformedCiphertext,
    RootMismatch,
    TagMismatch,
    DaRootMismatch,
    ZeroAnchorRejected,
    UnregisteredRecipient,
    EscrowProofRejected,
    NoteCommitMismatch,
}

/// Validated cryptographic parameters for 3-Choice Cuckoo Ternary `Ring71` Module-BLE (`DRGBLE1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CuckooBleParams {
    pub tier: SecurityTier,
    pub depth: usize,
    pub kappa: usize,
    pub eta_r: i64,
    pub eta_e: i64,
    pub drop_bits_int: u32,
    pub b_ct_int: u32,
    pub b_ct_leaf: u32,
    pub b_ct_enc: u32,
    pub b_ct_d: u32,
    pub smudge_bound: i64,
    pub keygen_beta: usize,
    pub enc_beta: usize,
    pub leaf_beta: usize,
    pub sis_rank_required: usize,
    pub crs_seed: [u8; 32],
}

impl CuckooBleParams {
    /// Automatically derive minimal validated `Standard128` (`beta >= 490`, `>= 129.8b` quantum
    /// Core-SVP, `Standard128` normal-form Module-SIS, `< p61 / 32 - 1` deterministic noise margin)
    /// parameters for ternary tree depth `depth` (`1..=12`).
    pub fn standard128(depth: usize, crs_seed: [u8; 32]) -> Result<Self, BleError> {
        Self::for_tier(SecurityTier::Standard128, depth, crs_seed)
    }

    /// Automatically derive minimal validated `Everyday80` (`beta >= 310`, `>= 82b` quantum Core-SVP)
    /// parameters for ternary tree depth `depth` (`1..=12`).
    pub fn everyday80(depth: usize, crs_seed: [u8; 32]) -> Result<Self, BleError> {
        Self::for_tier(SecurityTier::Everyday80, depth, crs_seed)
    }

    /// Derive minimal validated parameters for `(tier, depth)` by running `estimate_lwe_usvp_bkz_blocksize`
    /// and `sis_rank_ring71_for_tier` live.
    pub fn for_tier(tier: SecurityTier, depth: usize, crs_seed: [u8; 32]) -> Result<Self, BleError> {
        if depth == 0 || depth > MAX_TREE_DEPTH {
            return Err(BleError::InvalidParams);
        }
        let eta_r = 4i64;
        let eta_e = 4i64;
        let min_beta = match tier {
            SecurityTier::Standard128 => 490usize,
            SecurityTier::Everyday80 => 310usize,
        };
        let sigma = uniform_lwe_sigma(eta_r.min(eta_e));

        // Search upward for the minimal `kappa` satisfying BOTH primal-uSVP BKZ >= min_beta across
        // keygen, internal nodes, and leaf nodes AND `Standard128`/`Everyday80` normal-form MSIS.
        let mut chosen = None;
        for cand_k in 8..=64usize {
            let n_sec = cand_k * DEG71;
            let m_kg = n_sec;
            let m_enc = TERNARY_ARITY * n_sec;
            let m_leaf = (LEAF_PK_DIGITS * cand_k + LEAF_TAG_DIGITS) * DEG71;
            let b_kg = estimate_lwe_usvp_bkz_blocksize(n_sec, m_kg, P as u128, sigma);
            let b_enc = estimate_lwe_usvp_bkz_blocksize(n_sec, m_enc, P as u128, sigma);
            let b_leaf = estimate_lwe_usvp_bkz_blocksize(n_sec, m_leaf, P as u128, sigma);
            if b_kg < min_beta || b_enc < min_beta || b_leaf < min_beta {
                continue;
            }
            let beta_sis_sq = Self::normal_form_msis_beta_sq(cand_k);
            let req_sis = sis_rank_ring71_for_tier(beta_sis_sq, 1, tier);
            if req_sis <= cand_k {
                chosen = Some((cand_k, b_kg, b_enc, b_leaf, req_sis));
                break;
            }
        }
        let (kappa, keygen_beta, enc_beta, leaf_beta, sis_rank_required) =
            chosen.ok_or(BleError::InvalidParams)?;

        // Size modulus-switching bit-widths >= 52 bits (`err <= 255`) so every ciphertext block
        // maintains compact `k_bits <= 22` rounding noise directly provable inside hiding
        // `Phi71LnpLiteZk` through `L = 12` while staying > 3.6x smaller than 7 MiB at L = 10.
        let w_int = (depth as u128)
            * (TERNARY_ARITY as u128)
            * (kappa as u128)
            * RING71_INF_EXPANSION
            * (APPROX_INT_DIGIT_BOUND as u128);
        let b_ct_int = Self::min_compress_bits(w_int, NIBBLE4_DECODE_RADIUS / 6).max(52);

        let w_leaf = (kappa as u128)
            * (LEAF_PK_DIGITS as u128)
            * RING71_INF_EXPANSION
            * (LEAF_PK_DIGIT_BOUND as u128);
        let b_ct_leaf = Self::min_compress_bits(w_leaf, NIBBLE4_DECODE_RADIUS / 16).max(52);

        let w_enc = (kappa as u128) * RING71_INF_EXPANSION * (eta_r as u128);
        let b_ct_enc = Self::min_compress_bits(w_enc, NIBBLE4_DECODE_RADIUS / 64).max(52);

        let b_ct_d = 52u32;

        let mut params = Self {
            tier,
            depth,
            kappa,
            eta_r,
            eta_e,
            drop_bits_int: APPROX_INT_DROP_BITS,
            b_ct_int,
            b_ct_leaf,
            b_ct_enc,
            b_ct_d,
            smudge_bound: 0,
            keygen_beta,
            enc_beta,
            leaf_beta,
            sis_rank_required,
            crs_seed,
        };

        let base_noise = params.base_det_noise_without_smudge();
        // Reserve strict >= 2x deterministic safety margin below `NIBBLE4_DECODE_RADIUS`!
        let safe_half = NIBBLE4_DECODE_RADIUS / 2;
        if base_noise >= safe_half {
            return Err(BleError::NoiseBudgetExceeded {
                worst_case_noise: base_noise,
                limit: safe_half,
            });
        }
        let max_smudge = ((safe_half - base_noise) / 2).min(BLE_DEFAULT_SMUDGE_BOUND as u128);
        params.smudge_bound = max_smudge as i64;
        params.validate()?;
        Ok(params)
    }

    /// Exact normal-form Module-SIS extracted collision norm squared for `[A_0 | A_1 | A_2 | I_k]`:
    /// `||z||_2^2 <= 4 * (3 * k * 70 * B_g^2 + k * 70 * B_rem^2)`.
    pub const fn normal_form_msis_beta_sq(kappa: usize) -> u128 {
        let g = APPROX_INT_DIGIT_BOUND as u128;
        let r = APPROX_INT_REM_BOUND as u128;
        let term_g = (TERNARY_ARITY as u128) * (kappa as u128) * (DEG71 as u128) * g * g;
        let term_r = (kappa as u128) * (DEG71 as u128) * r * r;
        4u128 * (term_g + term_r)
    }

    /// Minimal `b in 10..=61` such that `ceil(P / 2^{b + 1}) * weight_l1 <= budget`.
    fn min_compress_bits(weight_l1: u128, budget: u128) -> u32 {
        for b in 10u32..=61u32 {
            let err = Self::compress_err_ceil(b);
            if err.saturating_mul(weight_l1) <= budget {
                return b;
            }
        }
        61
    }

    /// Worst-case per-coefficient `Compress_b` / `Decompress_b` rounding error `ceil(P / 2^{b+1})`.
    #[inline]
    pub const fn compress_err_ceil(bits: u32) -> u128 {
        if bits >= 61 {
            return 0;
        }
        let denom = 1u128 << (bits + 1);
        ((P as u128) + denom - 1) / denom
    }

    /// Total capacity `3^depth` of the ternary Cuckoo directory tree.
    pub const fn capacity(&self) -> usize {
        3usize.pow(self.depth as u32)
    }

    /// Worst-case single internal-level error (`rem` + `e_l * w_l`) in `Ring71`.
    pub const fn single_level_det_noise(&self) -> u128 {
        let k = self.kappa as u128;
        let eta_r = self.eta_r as u128;
        let eta_e = self.eta_e as u128;
        let rem_err = k * RING71_INF_EXPANSION * eta_r * (APPROX_INT_REM_BOUND as u128);
        let ew_err = (TERNARY_ARITY as u128)
            * k
            * RING71_INF_EXPANSION
            * eta_e
            * (APPROX_INT_DIGIT_BOUND as u128);
        rem_err + ew_err
    }

    /// Worst-case deterministic decryption noise excluding `smudge_bound` (includes internal
    /// telescoping, approx remainder, leaf exact gadgets, user MLWE noise, and modulus switching).
    pub const fn base_det_noise_without_smudge(&self) -> u128 {
        let k = self.kappa as u128;
        let eta_r = self.eta_r as u128;
        let eta_e = self.eta_e as u128;
        let int_lwe = (self.depth as u128) * self.single_level_det_noise();
        let leaf_pk = k * (LEAF_PK_DIGITS as u128) * RING71_INF_EXPANSION * eta_e * (LEAF_PK_DIGIT_BOUND as u128);
        let leaf_tag = (LEAF_TAG_DIGITS as u128) * RING71_INF_EXPANSION * eta_e * (LEAF_TAG_DIGIT_BOUND as u128);
        let user_lwe = 2u128 * k * RING71_INF_EXPANSION * eta_r * eta_e;

        let r_int = Self::compress_err_ceil(self.b_ct_int)
            * ((self.depth as u128) * (TERNARY_ARITY as u128) * k * RING71_INF_EXPANSION * (APPROX_INT_DIGIT_BOUND as u128));
        let r_leaf = Self::compress_err_ceil(self.b_ct_leaf)
            * (k * (LEAF_PK_DIGITS as u128) * RING71_INF_EXPANSION * (LEAF_PK_DIGIT_BOUND as u128));
        let r_enc = Self::compress_err_ceil(self.b_ct_enc) * (k * RING71_INF_EXPANSION * eta_r);
        let r_d = Self::compress_err_ceil(self.b_ct_d);

        int_lwe + leaf_pk + leaf_tag + user_lwe + r_int + r_leaf + r_enc + r_d
    }

    /// Total worst-case deterministic decryption noise including `smudge_bound`.
    pub const fn total_worst_case_det_noise(&self) -> u128 {
        self.base_det_noise_without_smudge() + (self.smudge_bound.unsigned_abs() as u128)
    }

    /// Re-verify all BKZ Core-SVP, Module-SIS, and deterministic 4-bit decryption invariants.
    pub fn validate(&self) -> Result<(), BleError> {
        if self.depth == 0
            || self.depth > MAX_TREE_DEPTH
            || self.kappa == 0
            || self.kappa > 64
            || self.eta_r <= 0
            || self.eta_e <= 0
            || self.smudge_bound < 0
            || self.drop_bits_int != APPROX_INT_DROP_BITS
            || !(10..=61).contains(&self.b_ct_int)
            || !(10..=61).contains(&self.b_ct_leaf)
            || !(10..=61).contains(&self.b_ct_enc)
            || !(6..=61).contains(&self.b_ct_d)
        {
            return Err(BleError::InvalidParams);
        }
        let min_beta = match self.tier {
            SecurityTier::Standard128 => 490usize,
            SecurityTier::Everyday80 => 310usize,
        };
        let sigma = uniform_lwe_sigma(self.eta_r.min(self.eta_e));
        let n_sec = self.kappa * DEG71;
        let b_kg = estimate_lwe_usvp_bkz_blocksize(n_sec, n_sec, P as u128, sigma);
        let b_enc = estimate_lwe_usvp_bkz_blocksize(n_sec, TERNARY_ARITY * n_sec, P as u128, sigma);
        let b_leaf = estimate_lwe_usvp_bkz_blocksize(
            n_sec,
            (LEAF_PK_DIGITS * self.kappa + LEAF_TAG_DIGITS) * DEG71,
            P as u128,
            sigma,
        );
        if b_kg < min_beta || b_enc < min_beta || b_leaf < min_beta {
            return Err(BleError::SecurityGateFailed {
                keygen_beta: b_kg,
                enc_beta: b_enc,
                leaf_beta: b_leaf,
                min_beta,
            });
        }
        let req_sis = sis_rank_ring71_for_tier(Self::normal_form_msis_beta_sq(self.kappa), 1, self.tier);
        if req_sis > self.kappa {
            return Err(BleError::SisGateFailed {
                required_kappa: req_sis,
                kappa: self.kappa,
            });
        }
        let tot = self.total_worst_case_det_noise();
        if tot >= NIBBLE4_DECODE_RADIUS {
            return Err(BleError::NoiseBudgetExceeded {
                worst_case_noise: tot,
                limit: NIBBLE4_DECODE_RADIUS,
            });
        }
        Ok(())
    }

    /// Exact quantum Core-SVP security bits `0.265 * min(keygen_beta, enc_beta, leaf_beta)`.
    pub fn quantum_core_svp_bits(&self) -> f64 {
        core_svp_quantum_bits(self.keygen_beta.min(self.enc_beta).min(self.leaf_beta))
    }

    /// Exact serialized byte length of a single candidate path ciphertext.
    pub const fn path_wire_bytes(&self) -> usize {
        let int_bytes = (self.depth * TERNARY_ARITY * self.kappa * DEG71 * (self.b_ct_int as usize)).div_ceil(8);
        let leaf_bytes = (LEAF_PK_DIGITS * self.kappa * DEG71 * (self.b_ct_leaf as usize)).div_ceil(8);
        let enc_bytes = (self.kappa * DEG71 * (self.b_ct_enc as usize)).div_ceil(8);
        let d_bytes = (DEG71 * (self.b_ct_d as usize)).div_ceil(8);
        int_bytes + leaf_bytes + enc_bytes + d_bytes
    }

    /// Exact serialized byte length of a full 3-choice `DRGBLE1` ciphertext.
    pub const fn ciphertext_wire_bytes(&self) -> usize {
        // Header: magic(8) + tier(1) + depth(1) + kappa(2) + root_digest(32) + tag_digest(48) = 92 B
        BLE_CT_HEADER_BYTES + CUCKOO_CHOICES * self.path_wire_bytes()
    }
}

/// Pre-expanded transparent public matrices in `Ring71Ntt` derived solely from `crs_seed`.
#[derive(Clone)]
pub struct CuckooBleMatrices {
    /// Internal ternary node blocks `A_0, A_1, A_2`, each `kappa x kappa` (`d_int = 1`).
    pub a_int: [Vec<Vec<Ring71Ntt>>; TERNARY_ARITY],
    /// Leaf public-key commitment matrix `A_pk` of shape `kappa x (kappa * 3)`.
    pub a_pk: Vec<Vec<Ring71Ntt>>,
    /// Leaf identity-tag commitment matrix `A_tag` of shape `kappa x 6`.
    pub a_tag: Vec<Vec<Ring71Ntt>>,
    /// User normal-form Module-LWE public matrix `B` of shape `kappa x kappa`.
    pub b_pk: Vec<Vec<Ring71Ntt>>,
    /// Hiding Module-LWE / binding Module-SIS note commitment matrix `A_note_k` (`kappa_note x 4`).
    pub a_note_k: Vec<Vec<Ring71Ntt>>,
    /// Hiding Module-LWE blinding matrix `A_note_r` (`kappa_note x note_blinders`).
    pub a_note_r: Vec<Vec<Ring71Ntt>>,
    /// Rank `kappa_note` of the hiding `Ring71` note commitment.
    pub note_kappa: usize,
    /// Number of short `Ring71` Module-LWE blinder rings `r_note` for `cm_note_ring`.
    pub note_blinders: usize,
}

impl CuckooBleMatrices {
    fn sample_matrix(crs_seed: &[u8; 32], label: &[u8], rows: usize, cols: usize) -> Vec<Vec<Ring71Ntt>> {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRGBLE1/MAT/v1");
        h.absorb(crs_seed);
        h.absorb(label);
        h.absorb_u64(rows as u64);
        h.absorb_u64(cols as u64);
        let mat_seed = h.digest32();
        let mut rng = XofRng::from_seed(mat_seed);
        let mut mat = Vec::with_capacity(rows);
        for _ in 0..rows {
            let mut row = Vec::with_capacity(cols);
            for _ in 0..cols {
                let elem = Ring71Coeff(core::array::from_fn(|_| rng.fp()));
                row.push(elem.to_ntt());
            }
            mat.push(row);
        }
        mat
    }

    pub fn expand(params: &CuckooBleParams) -> Self {
        let k = params.kappa;
        let a_int = [
            Self::sample_matrix(&params.crs_seed, b"A_INT_0", k, k),
            Self::sample_matrix(&params.crs_seed, b"A_INT_1", k, k),
            Self::sample_matrix(&params.crs_seed, b"A_INT_2", k, k),
        ];
        let a_pk = Self::sample_matrix(&params.crs_seed, b"A_LEAF_PK", k, k * LEAF_PK_DIGITS);
        let a_tag = Self::sample_matrix(&params.crs_seed, b"A_LEAF_TAG", k, LEAF_TAG_DIGITS);
        let b_pk = Self::sample_matrix(&params.crs_seed, b"B_USER_PK", k, k);
        // Size `note_kappa` for extracted `LNP-Lite` MSIS binding + `note_blinders` for MLWE hiding!
        let note_kappa = sis_rank_ring71_for_tier(1u128 << 56, 1, params.tier).max(16);
        let note_blinders = mlwe_hiding_min_blinders(note_kappa, params.eta_r as u64, params.tier);
        let a_note_k = Self::sample_matrix(&params.crs_seed, b"A_NOTE_K", note_kappa, 4);
        let a_note_r = Self::sample_matrix(&params.crs_seed, b"A_NOTE_R", note_kappa, note_blinders);
        Self {
            a_int,
            a_pk,
            a_tag,
            b_pk,
            a_note_k,
            a_note_r,
            note_kappa,
            note_blinders,
        }
    }
}

/// Shared execution context pairing immutable validated [`CuckooBleParams`] with pre-expanded
/// `Ring71Ntt` matrices and lazily-cached hiding `Phi71LnpLiteZk` CRS.
#[derive(Clone)]
pub struct CuckooBleContext {
    params: CuckooBleParams,
    mats: Arc<CuckooBleMatrices>,
    escrow_lnp_shape: Arc<LnpLiteShape>,
    escrow_lnp_crs_seed: [u8; 32],
    escrow_lnp_crs: Arc<OnceLock<Arc<LnpLiteCrs>>>,
}

impl CuckooBleContext {
    pub fn new(params: CuckooBleParams) -> Result<Self, BleError> {
        params.validate()?;
        let mats = Arc::new(CuckooBleMatrices::expand(&params));
        let escrow_lnp_shape = Arc::new(build_ble_escrow_lnp_shape(&params, &mats)?);
        let escrow_lnp_crs_seed = {
            let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
            h.absorb(b"DRGBLE1/ESCROW-LNP-CRS/v2");
            h.absorb(&params.crs_seed);
            h.absorb_u64(params.depth as u64);
            h.absorb_u64(params.kappa as u64);
            h.digest32()
        };
        Ok(Self {
            params,
            mats,
            escrow_lnp_shape,
            escrow_lnp_crs_seed,
            escrow_lnp_crs: Arc::new(OnceLock::new()),
        })
    }

    pub fn standard128(depth: usize, crs_seed: [u8; 32]) -> Result<Self, BleError> {
        Self::new(CuckooBleParams::standard128(depth, crs_seed)?)
    }

    pub fn everyday80(depth: usize, crs_seed: [u8; 32]) -> Result<Self, BleError> {
        Self::new(CuckooBleParams::everyday80(depth, crs_seed)?)
    }

    /// Read-only access to the validated [`CuckooBleParams`].
    #[inline]
    pub fn params(&self) -> &CuckooBleParams {
        &self.params
    }

    /// Read-only access to the pre-expanded transparent `Ring71Ntt` matrices.
    #[inline]
    pub fn mats(&self) -> &CuckooBleMatrices {
        &self.mats
    }

    pub(crate) fn escrow_lnp_shape(&self) -> &LnpLiteShape {
        &self.escrow_lnp_shape
    }

    pub(crate) fn escrow_lnp_crs(&self) -> &LnpLiteCrs {
        self.escrow_lnp_crs
            .get_or_init(|| {
                Arc::new(LnpLiteCrs::setup(
                    &self.escrow_lnp_shape,
                    self.escrow_lnp_crs_seed,
                ))
            })
            .as_ref()
    }
}

/// User secret key `s_id in [-eta_r, eta_r]^{kappa * 70}` (zeroized on drop).
#[derive(Clone)]
pub struct BleUserSecretKey {
    pub s: Vec<Ring71Coeff>,
}

impl Drop for BleUserSecretKey {
    fn drop(&mut self) {
        zeroize_rings(&mut self.s);
    }
}

/// User public key `pk_id = B * s_id + e_pk in Ring71^kappa`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BleUserPublicKey {
    pub pk: Vec<Ring71Coeff>,
}

/// Public directory root `root_y in Ring71^kappa` (`kappa * 534 B`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BleDirectoryRoot {
    pub root: Vec<Ring71Coeff>,
}

impl BleDirectoryRoot {
    pub fn zero(kappa: usize) -> Self {
        Self {
            root: vec![Ring71Coeff::ZERO; kappa],
        }
    }

    pub fn to_wire_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.root.len() * RING71_WIRE_BYTES);
        for r in &self.root {
            out.extend_from_slice(&r.to_wire_bytes());
        }
        out
    }

    pub fn digest32(&self) -> [u8; 32] {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRGBLE1/DIR_ROOT/v1");
        h.absorb_u64(self.root.len() as u64);
        for r in &self.root {
            h.absorb(&r.to_wire_bytes());
        }
        h.digest32()
    }
}

/// Registration receipt emitted by [`CuckooBleCurator::register`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RegistrationOutcome {
    pub slot: usize,
    pub choice_index: usize,
    pub evictions: usize,
    pub root: BleDirectoryRoot,
}

/// `O(L)` local decryption witness for a registered user.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BleDecryptionWitness {
    pub id: Vec<u8>,
    pub slot: usize,
    pub choice_index: usize,
    pub path_trits: Vec<u8>,
    /// At each top-down level `l in 0..L`, the 3 sibling node commitments `[y_0, y_1, y_2]`.
    pub level_siblings: Vec<[Vec<Ring71Coeff>; TERNARY_ARITY]>,
    pub leaf_pk: BleUserPublicKey,
    pub root_digest: [u8; 32],
}

/// Compressed single-path ciphertext bytes (`c_int || c_leaf || c_enc || d`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlePathCiphertextWire {
    pub c_int_packed: Vec<u8>,
    pub c_leaf_packed: Vec<u8>,
    pub c_enc_packed: Vec<u8>,
    pub d_packed: Vec<u8>,
}

/// Complete 3-choice `DRGBLE1` ciphertext (air-gapped, zero directory access).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CuckooBleCiphertext {
    pub tier: SecurityTier,
    pub depth: usize,
    pub kappa: usize,
    pub root_digest: [u8; 32],
    /// 384-bit (`48 B`) identity tag commitment (128-bit quantum birthday collision isolation).
    pub tag_digest: [u8; BLE_TAG_DIGEST_BYTES],
    pub paths: [BlePathCiphertextWire; CUCKOO_CHOICES],
}

// ---------------------------------------------------------------------------------------------
// Core `Ring71` Gadget, Compression, Packing, Nibble Encoding & Sampling Primitives

/// Deterministically map an arbitrary identity byte slice to a guaranteed non-zero 384-bit-entropy
/// `Ring71` tag (`12 x u32` = `48 B`).
pub fn id_to_tag_ring(id: &[u8]) -> Ring71Coeff {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRGBLE1/ID_TAG/v2");
    h.absorb_u64(id.len() as u64);
    h.absorb(id);
    let mut dig = [0u8; BLE_TAG_DIGEST_BYTES];
    h.squeeze(&mut dig);
    let mut c = [Fp::ZERO; DEG71];
    for i in 0..12 {
        let mut w = u32::from_le_bytes(dig[4 * i..4 * (i + 1)].try_into().expect("4 bytes"));
        if i == 0 {
            w |= 1; // Guarantees `tag != 0` in `Ring71 = GF(p61^70)`.
        }
        c[i] = Fp::new(u64::from(w));
    }
    Ring71Coeff(c)
}

/// Canonical 48-byte (`384`-bit) digest of an identity's non-zero `Ring71` tag.
pub fn id_tag_digest(id: &[u8]) -> [u8; BLE_TAG_DIGEST_BYTES] {
    let tag = id_to_tag_ring(id);
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRGBLE1/ID_TAG_DIGEST/v2");
    h.absorb(&tag.to_wire_bytes());
    let mut out = [0u8; BLE_TAG_DIGEST_BYTES];
    h.squeeze(&mut out);
    out
}

/// Derive 3 guaranteed-distinct candidate leaf slots `{h_0(id), h_1(id), h_2(id)} ⊂ [0, 3^depth)`.
pub fn candidate_slots(depth: usize, id: &[u8]) -> Result<[usize; CUCKOO_CHOICES], BleError> {
    if depth == 0 || depth > MAX_TREE_DEPTH {
        return Err(BleError::InvalidParams);
    }
    let cap = 3usize.pow(depth as u32);
    if cap < CUCKOO_CHOICES {
        return Err(BleError::InvalidParams);
    }
    let mut slots = [0usize; CUCKOO_CHOICES];
    let mut found = 0usize;
    let mut ctr = 0u64;
    while found < CUCKOO_CHOICES {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRGBLE1/CUCKOO_SLOT/v1");
        h.absorb_u64(depth as u64);
        h.absorb_u64(id.len() as u64);
        h.absorb(id);
        h.absorb_u64(ctr);
        ctr += 1;
        let dig = h.digest32();
        let raw = u64::from_le_bytes(dig[0..8].try_into().expect("8 bytes"));
        let cand = (raw as usize) % cap;
        if !slots[..found].contains(&cand) {
            slots[found] = cand;
            found += 1;
        }
    }
    Ok(slots)
}

/// Convert leaf slot index `0..3^depth` to top-down base-3 trits (`path[0]` = root branch).
pub fn slot_to_path_trits(depth: usize, mut slot: usize) -> Vec<u8> {
    let mut trits = vec![0u8; depth];
    for l in (0..depth).rev() {
        trits[l] = (slot % TERNARY_ARITY) as u8;
        slot /= TERNARY_ARITY;
    }
    trits
}

/// 1-digit balanced approximate gadget decomposition `w = round(centered(x) / 2^{36})`.
/// Satisfies `w * 2^{36} + rem == centered(x)` with `|rem| <= 2^{35}` and `|w| <= 16_646_144`.
#[inline]
pub fn decompose_approx_int_ring(elem: &Ring71Coeff) -> Ring71Coeff {
    const BASE: i64 = 1i64 << APPROX_INT_DROP_BITS;
    const HALF: i64 = 1i64 << (APPROX_INT_DROP_BITS - 1);
    const MASK: i64 = BASE - 1;
    let mut out = [Fp::ZERO; DEG71];
    for (i, &v) in elem.0.iter().enumerate() {
        let cur = centered_fp(v);
        let mut rem = cur & MASK;
        if rem > HALF {
            rem -= BASE;
        }
        let w = (cur - rem) >> APPROX_INT_DROP_BITS;
        out[i] = fp_from_signed(w);
    }
    Ring71Coeff(out)
}

/// Decompose a length-`kappa` node commitment with the 1-digit approximate internal gadget.
fn decompose_approx_int_vec(v: &[Ring71Coeff]) -> Vec<Ring71Coeff> {
    v.iter().map(decompose_approx_int_ring).collect()
}

/// Exact balanced leaf PK decomposition (`3` digits of `21` bits per ring -> `3 * kappa` rings).
fn decompose_leaf_pk_vec(pk: &[Ring71Coeff]) -> Vec<Ring71Coeff> {
    let mut out = Vec::with_capacity(pk.len() * LEAF_PK_DIGITS);
    for r in pk {
        out.extend(decompose_balanced71(r, LEAF_PK_DIGIT_BITS, LEAF_PK_DIGITS));
    }
    out
}

/// Exact balanced leaf tag decomposition (`6` digits of `11` bits).
fn decompose_leaf_tag(tag: &Ring71Coeff) -> Vec<Ring71Coeff> {
    decompose_balanced71(tag, LEAF_TAG_DIGIT_BITS, LEAF_TAG_DIGITS)
}

#[inline]
fn compress_fp(x: Fp, bits: u32) -> u64 {
    if bits >= 61 {
        return x.value();
    }
    let p = P as u128;
    let num = ((x.value() as u128) << bits) + (p >> 1);
    let mask = (1u128 << bits) - 1;
    ((num / p) & mask) as u64
}

#[inline]
fn decompress_fp(c: u64, bits: u32) -> Fp {
    if bits >= 61 {
        return Fp::new(c);
    }
    let p = P as u128;
    let half = 1u128 << (bits - 1);
    let v = (((c as u128) * p + half) >> bits) as u64;
    Fp::new(v)
}

/// Bit-pack compressed `Ring71Coeff` vectors at `bits` bits per coefficient.
fn pack_compressed_rings(rings: &[Ring71Coeff], bits: u32) -> Vec<u8> {
    let total_coeffs = rings.len() * DEG71;
    let total_bytes = (total_coeffs * (bits as usize)).div_ceil(8);
    let mut out = vec![0u8; total_bytes];
    let mut acc = 0u128;
    let mut nbits = 0u32;
    let mut pos = 0usize;
    for r in rings {
        for &c in &r.0 {
            let cv = compress_fp(c, bits) as u128;
            acc |= cv << nbits;
            nbits += bits;
            while nbits >= 8 {
                out[pos] = acc as u8;
                pos += 1;
                acc >>= 8;
                nbits -= 8;
            }
        }
    }
    if nbits > 0 {
        out[pos] = acc as u8;
    }
    out
}

/// Unpack and decompress `count` `Ring71Coeff` elements packed at `bits` bits per coefficient.
fn unpack_compressed_rings(bytes: &[u8], count: usize, bits: u32) -> Result<Vec<Ring71Coeff>, BleError> {
    let expected = (count * DEG71 * (bits as usize)).div_ceil(8);
    if bytes.len() != expected {
        return Err(BleError::MalformedCiphertext);
    }
    let mask = if bits == 64 { u128::MAX } else { (1u128 << bits) - 1 };
    let mut out = Vec::with_capacity(count);
    let mut acc = 0u128;
    let mut nbits = 0u32;
    let mut pos = 0usize;
    for _ in 0..count {
        let mut coeffs = [Fp::ZERO; DEG71];
        for slot in &mut coeffs {
            while nbits < bits {
                if pos >= bytes.len() {
                    return Err(BleError::MalformedCiphertext);
                }
                acc |= (bytes[pos] as u128) << nbits;
                pos += 1;
                nbits += 8;
            }
            let c = (acc & mask) as u64;
            if bits >= 61 && c >= P {
                return Err(BleError::MalformedCiphertext);
            }
            *slot = decompress_fp(c, bits);
            acc >>= bits;
            nbits -= bits;
        }
        out.push(Ring71Coeff(coeffs));
    }
    if acc != 0 {
        return Err(BleError::MalformedCiphertext);
    }
    Ok(out)
}

/// Encode 32-byte `msg32` (`64` 4-bit nibbles = `256` bits) into one `Ring71Coeff`.
pub fn encode_msg32_nibble4(msg32: &[u8; 32]) -> Ring71Coeff {
    let mut coeffs = [Fp::ZERO; DEG71];
    let p = P as u128;
    for (i, &byte) in msg32.iter().enumerate() {
        let lo = (byte & 0x0F) as u128;
        let hi = (byte >> 4) as u128;
        coeffs[2 * i] = Fp::new(((lo * p + 8) / 16) as u64);
        coeffs[2 * i + 1] = Fp::new(((hi * p + 8) / 16) as u64);
    }
    Ring71Coeff(coeffs)
}

/// Decode 32-byte `msg32` (`64` 4-bit nibbles) from a noisy `Ring71Coeff` (exact when `|err| < P/32 - 1`).
pub fn decode_msg32_nibble4(noisy: &Ring71Coeff) -> [u8; 32] {
    let mut out = [0u8; 32];
    let p = P as u128;
    let half_p = p / 2;
    for (i, slot) in out.iter_mut().enumerate() {
        let lo = (((noisy.0[2 * i].value() as u128 * 16 + half_p) / p) % 16) as u8;
        let hi = (((noisy.0[2 * i + 1].value() as u128 * 16 + half_p) / p) % 16) as u8;
        *slot = lo | (hi << 4);
    }
    out
}

/// Sample a uniform integer in `[-bound, bound]` via rejection sampling from `XofRng`.
#[inline]
fn sample_uniform_signed(rng: &mut XofRng, bound: i64) -> i64 {
    if bound <= 0 {
        return 0;
    }
    let span = (2u64 * (bound as u64)) + 1;
    let limit = (u64::MAX / span) * span;
    loop {
        let v = rng.next_u64();
        if v < limit {
            return ((v % span) as i64) - bound;
        }
    }
}

fn sample_short_ring(rng: &mut XofRng, bound: i64) -> Ring71Coeff {
    let coeffs = core::array::from_fn(|_| sample_uniform_signed(rng, bound));
    Ring71Coeff::from_signed(&coeffs)
}

fn sample_short_vec(rng: &mut XofRng, len: usize, bound: i64) -> Vec<Ring71Coeff> {
    (0..len).map(|_| sample_short_ring(rng, bound)).collect()
}

/// Compute `M * v` (`rows` `Ring71Coeff` outputs) using `Ring71Ntt` lazy accumulators.
fn mat_mul_vec(mat: &[Vec<Ring71Ntt>], v: &[Ring71Coeff]) -> Vec<Ring71Coeff> {
    if v.iter().all(Ring71Coeff::is_zero) {
        return vec![Ring71Coeff::ZERO; mat.len()];
    }
    let v_ntt: Vec<Ring71Ntt> = v.iter().map(Ring71Coeff::to_ntt).collect();
    mat.iter().map(|row| dot71_acc(row, &v_ntt).reduce()).collect()
}

/// Compute `r^T * M` (`cols` `Ring71Coeff` outputs) using `Ring71Ntt` lazy accumulators.
fn vec_mul_mat(r_ntt: &[Ring71Ntt], mat: &[Vec<Ring71Ntt>]) -> Vec<Ring71Coeff> {
    let cols = mat[0].len();
    let mut accs = vec![Ring71Acc::ZERO; cols];
    for (row_idx, row) in mat.iter().enumerate() {
        let ri = &r_ntt[row_idx];
        for c in 0..cols {
            accs[c].add_assign(&ri.mul(&row[c]));
        }
    }
    accs.iter().map(Ring71Acc::reduce).collect()
}

/// Inner product `<a, b>` of two equal-length `Ring71Coeff` vectors.
fn dot_rings(a: &[Ring71Coeff], b: &[Ring71Coeff]) -> Ring71Coeff {
    debug_assert_eq!(a.len(), b.len());
    let a_ntt: Vec<Ring71Ntt> = a.iter().map(Ring71Coeff::to_ntt).collect();
    let b_ntt: Vec<Ring71Ntt> = b.iter().map(Ring71Coeff::to_ntt).collect();
    dot71_acc(&a_ntt, &b_ntt).reduce()
}

fn vec_add_rings(a: &[Ring71Coeff], b: &[Ring71Coeff]) -> Vec<Ring71Coeff> {
    a.iter().zip(b).map(|(x, y)| x.add(y)).collect()
}

fn vec_sub_rings(a: &[Ring71Coeff], b: &[Ring71Coeff]) -> Vec<Ring71Coeff> {
    a.iter().zip(b).map(|(x, y)| x.sub(y)).collect()
}

fn scale_ring_fp(r: &Ring71Coeff, s: Fp) -> Ring71Coeff {
    Ring71Coeff(core::array::from_fn(|i| r.0[i] * s))
}

// ---------------------------------------------------------------------------------------------
// User Keygen

/// Generate a plain normal-form Module-LWE user keypair `pk = B * s + e_pk (mod p61)` using
/// OS CSPRNG entropy.
pub fn keygen_os(ctx: &CuckooBleContext) -> Result<(BleUserSecretKey, BleUserPublicKey), BleError> {
    let mut rng = XofRng::from_os().map_err(|_| BleError::Entropy)?;
    let mut seed = [0u8; 32];
    rng.fill(&mut seed);
    let pair = keygen_with_seed(ctx, seed);
    zeroize_bytes(&mut seed);
    Ok(pair)
}

/// Generate a plain normal-form Module-LWE user keypair `pk = B * s + e_pk (mod p61)` from a
/// caller-supplied seed, domain-separated from encryption streams.
pub fn keygen_with_seed(ctx: &CuckooBleContext, seed32: [u8; 32]) -> (BleUserSecretKey, BleUserPublicKey) {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRGBLE1/KEYGEN-SEED/v2");
    h.absorb(&ctx.params.crs_seed);
    h.absorb(&seed32);
    let mut kg_seed = h.digest32();
    let mut rng = XofRng::from_seed(kg_seed);
    zeroize_bytes(&mut kg_seed);
    let k = ctx.params.kappa;
    let s = sample_short_vec(&mut rng, k, ctx.params.eta_r);
    let mut e_pk = sample_short_vec(&mut rng, k, ctx.params.eta_e);
    let bs = mat_mul_vec(&ctx.mats.b_pk, &s);
    let pk = vec_add_rings(&bs, &e_pk);
    zeroize_rings(&mut e_pk);
    (BleUserSecretKey { s }, BleUserPublicKey { pk })
}

// ---------------------------------------------------------------------------------------------
// Deterministic 3-Choice Cuckoo Ternary Directory Curator (Transactional + Versioned Snapshots)

#[derive(Clone)]
struct LeafEntry {
    id: Vec<u8>,
    pk: BleUserPublicKey,
    leaf_commit: Vec<Ring71Coeff>,
}

/// The values one key of a map has held, each with the version it was first held in.
struct Versions<V>(Vec<(u64, V)>);

impl<V> Versions<V> {
    fn set(log: &mut BTreeMap<usize, Self>, key: usize, version: u64, value: V) {
        let values = &mut log.entry(key).or_insert_with(|| Self(Vec::new())).0;
        if values.last().is_some_and(|(v, _)| *v == version) {
            values.pop();
        }
        values.push((version, value));
    }

    fn at(log: &BTreeMap<usize, Self>, key: usize, version: u64) -> Option<&V> {
        let values = &log.get(&key)?.0;
        let held = values.partition_point(|(v, _)| *v <= version);
        Some(&values[held.checked_sub(1)?].1)
    }
}

/// Transparent deterministic 3-choice Cuckoo Ternary directory curator.
///
/// A registration updates `O(L)` nodes a placement and keeps their earlier values, so a witness can
/// be read at any earlier root ([`Self::witness_for_at_root`]) and history costs `O(L)` a placement.
pub struct CuckooBleCurator {
    ctx: CuckooBleContext,
    /// Occupied leaves indexed by slot `0..3^depth`.
    leaves: BTreeMap<usize, LeafEntry>,
    /// Reverse index `id -> slot` for fast duplicate checks and witness extraction.
    id_to_slot: BTreeMap<Vec<u8>, usize>,
    /// Internal ternary node commitments `nodes[level]` (`level = 0` is parent of leaves,
    /// `level = depth - 1, node_id = 0` is the directory root!).
    nodes: Vec<BTreeMap<usize, Vec<Ring71Coeff>>>,
    total_evictions: usize,
    /// Every version of the leaves and nodes.
    leaf_log: BTreeMap<usize, Versions<LeafEntry>>,
    node_log: Vec<BTreeMap<usize, Versions<Vec<Ring71Coeff>>>>,
    /// The version the next completed registration makes; version 0 is the empty directory.
    next_version: u64,
    /// Version and root by `root.digest32()`.
    root_history: BTreeMap<[u8; 32], (u64, BleDirectoryRoot)>,
}

impl CuckooBleCurator {
    pub fn new(ctx: CuckooBleContext) -> Self {
        let depth = ctx.params.depth;
        let mut curator = Self {
            ctx,
            leaves: BTreeMap::new(),
            id_to_slot: BTreeMap::new(),
            nodes: vec![BTreeMap::new(); depth],
            total_evictions: 0,
            leaf_log: BTreeMap::new(),
            node_log: (0..depth).map(|_| BTreeMap::new()).collect(),
            next_version: 0,
            root_history: BTreeMap::new(),
        };
        curator.close_version();
        curator
    }

    fn close_version(&mut self) {
        let root = self.root();
        self.root_history.insert(root.digest32(), (self.next_version, root));
        self.next_version += 1;
    }

    /// Retrieve a previously committed directory root by its 32-byte digest.
    pub fn root_by_digest(&self, root_digest: &[u8; 32]) -> Option<BleDirectoryRoot> {
        self.root_history.get(root_digest).map(|(_, root)| root.clone())
    }

    pub fn context(&self) -> &CuckooBleContext {
        &self.ctx
    }

    pub fn len(&self) -> usize {
        self.leaves.len()
    }

    pub fn is_empty(&self) -> bool {
        self.leaves.is_empty()
    }

    pub fn total_evictions(&self) -> usize {
        self.total_evictions
    }

    pub fn root(&self) -> BleDirectoryRoot {
        let top = self.ctx.params.depth - 1;
        let root = self.nodes[top]
            .get(&0)
            .cloned()
            .unwrap_or_else(|| vec![Ring71Coeff::ZERO; self.ctx.params.kappa]);
        BleDirectoryRoot { root }
    }

    /// Return the occupant identity at `slot` (if any).
    pub fn occupant_at(&self, slot: usize) -> Option<&[u8]> {
        self.leaves.get(&slot).map(|e| e.id.as_slice())
    }

    /// Compute the exact leaf commitment `A_tag * G_tag^{-1}(tag) + A_pk * G_leaf^{-1}(pk)`.
    pub fn compute_leaf_commit(&self, tag: &Ring71Coeff, pk: &BleUserPublicKey) -> Vec<Ring71Coeff> {
        let tag_digits = decompose_leaf_tag(tag);
        let pk_digits = decompose_leaf_pk_vec(&pk.pk);
        let c_tag = mat_mul_vec(&self.ctx.mats.a_tag, &tag_digits);
        let c_pk = mat_mul_vec(&self.ctx.mats.a_pk, &pk_digits);
        vec_add_rings(&c_tag, &c_pk)
    }

    fn get_node(&self, level: usize, node_id: usize) -> Vec<Ring71Coeff> {
        self.nodes[level]
            .get(&node_id)
            .cloned()
            .unwrap_or_else(|| vec![Ring71Coeff::ZERO; self.ctx.params.kappa])
    }

    /// Update leaf `slot` from `old_commit` to `new_commit` in `O(L)` additive `Ring71` delta ops!
    fn update_tree_path_delta(
        &mut self,
        slot: usize,
        old_commit: &[Ring71Coeff],
        new_commit: &[Ring71Coeff],
    ) {
        let mut cur_id = slot;
        let mut cur_old_w = decompose_approx_int_vec(old_commit);
        let mut cur_new_w = decompose_approx_int_vec(new_commit);
        for level in 0..self.ctx.params.depth {
            let branch = cur_id % TERNARY_ARITY;
            let parent_id = cur_id / TERNARY_ARITY;
            let delta_w = vec_sub_rings(&cur_new_w, &cur_old_w);
            let old_parent = self.get_node(level, parent_id);
            let delta_parent = mat_mul_vec(&self.ctx.mats.a_int[branch], &delta_w);
            let new_parent = vec_add_rings(&old_parent, &delta_parent);
            Versions::set(&mut self.node_log[level], parent_id, self.next_version, new_parent.clone());

            if new_parent.iter().all(Ring71Coeff::is_zero) {
                self.nodes[level].remove(&parent_id);
            } else {
                self.nodes[level].insert(parent_id, new_parent.clone());
            }

            if level + 1 < self.ctx.params.depth {
                cur_old_w = decompose_approx_int_vec(&old_parent);
                cur_new_w = decompose_approx_int_vec(&new_parent);
            }
            cur_id = parent_id;
        }
    }

    fn place_entry_at(&mut self, slot: usize, entry: LeafEntry) -> Option<LeafEntry> {
        let zero = vec![Ring71Coeff::ZERO; self.ctx.params.kappa];
        let new_commit = entry.leaf_commit.clone();
        Versions::set(&mut self.leaf_log, slot, self.next_version, entry.clone());
        let old_entry = self.leaves.insert(slot, entry);
        let old_commit = old_entry.as_ref().map(|e| e.leaf_commit.as_slice()).unwrap_or(&zero);
        self.update_tree_path_delta(slot, old_commit, &new_commit);
        old_entry
    }

    /// Register `(id, pk)` via transactional deterministic 3-choice Cuckoo hashing with bounded kick
    /// loop (on `TableFull`, directory leaves, reverse maps, nodes, and counters remain
    /// byte-for-byte unchanged!).
    pub fn register(
        &mut self,
        id: &[u8],
        pk: &BleUserPublicKey,
    ) -> Result<RegistrationOutcome, BleError> {
        if pk.pk.len() != self.ctx.params.kappa {
            return Err(BleError::MalformedKey);
        }
        if pk.pk.iter().all(Ring71Coeff::is_zero) {
            return Err(BleError::MalformedKey);
        }
        if self.id_to_slot.contains_key(id) {
            return Err(BleError::AlreadyRegistered);
        }
        let depth = self.ctx.params.depth;
        let target_cands = candidate_slots(depth, id)?;
        let tag = id_to_tag_ring(id);
        let leaf_commit = self.compute_leaf_commit(&tag, pk);
        let new_entry = LeafEntry {
            id: id.to_vec(),
            pk: pk.clone(),
            leaf_commit,
        };

        // Fast path: pick first empty candidate slot among `{h_0(id), h_1(id), h_2(id)}`.
        for (choice_idx, &slot) in target_cands.iter().enumerate() {
            if !self.leaves.contains_key(&slot) {
                self.id_to_slot.insert(new_entry.id.clone(), slot);
                self.place_entry_at(slot, new_entry);
                self.close_version();
                return Ok(RegistrationOutcome {
                    slot,
                    choice_index: choice_idx,
                    evictions: 0,
                    root: self.root(),
                });
            }
        }

        // Transactional Phase 1: Precompute the exact eviction sequence on a lightweight
        // slot->id overlay WITHOUT mutating `self.leaves`, `self.id_to_slot`, `self.nodes`, or
        // `self.total_evictions`. If `MAX_CUCKOO_KICKS` is exhausted, return `TableFull` cleanly!
        let mut sim_overlay: BTreeMap<usize, Vec<u8>> = BTreeMap::new();
        let mut kick_slots: Vec<usize> = Vec::new();
        let mut cur_id = id.to_vec();
        let mut prev_slot: Option<usize> = None;
        let mut free_slot: Option<usize> = None;

        for kick in 0..MAX_CUCKOO_KICKS {
            let cands = candidate_slots(depth, &cur_id)?;
            if let Some(&s) = cands
                .iter()
                .find(|&&s| !sim_overlay.contains_key(&s) && !self.leaves.contains_key(&s))
            {
                free_slot = Some(s);
                break;
            }
            let pick_idx = {
                let base = kick % CUCKOO_CHOICES;
                if Some(cands[base]) == prev_slot {
                    (base + 1) % CUCKOO_CHOICES
                } else {
                    base
                }
            };
            let evict_slot = cands[pick_idx];
            let evicted_id = sim_overlay
                .get(&evict_slot)
                .cloned()
                .or_else(|| self.leaves.get(&evict_slot).map(|e| e.id.clone()))
                .expect("slot must be occupied");
            sim_overlay.insert(evict_slot, cur_id);
            kick_slots.push(evict_slot);
            prev_slot = Some(evict_slot);
            cur_id = evicted_id;
        }

        let Some(final_free) = free_slot else {
            return Err(BleError::TableFull {
                kicks: MAX_CUCKOO_KICKS,
            });
        };

        // Transactional Phase 2: Replay the verified eviction plan infallibly onto `self`.
        let evictions = kick_slots.len();
        let mut cur_entry = new_entry;
        for evict_slot in kick_slots {
            let incoming_id = cur_entry.id.clone();
            let evicted = self
                .place_entry_at(evict_slot, cur_entry)
                .expect("slot was occupied");
            self.id_to_slot.insert(incoming_id, evict_slot);
            cur_entry = evicted;
        }
        let last_id = cur_entry.id.clone();
        self.id_to_slot.insert(last_id, final_free);
        self.place_entry_at(final_free, cur_entry);
        self.total_evictions += evictions;
        self.close_version();

        let final_slot = *self.id_to_slot.get(id).expect("registered");
        let choice_index = target_cands
            .iter()
            .position(|&cs| cs == final_slot)
            .expect("slot is one of 3 candidates");
        Ok(RegistrationOutcome {
            slot: final_slot,
            choice_index,
            evictions,
            root: self.root(),
        })
    }

    /// Reference bottom-up full recomputation of the entire directory root (for audit tests).
    pub fn full_recommit_root(&self) -> BleDirectoryRoot {
        let mut cur_map: BTreeMap<usize, Vec<Ring71Coeff>> = self
            .leaves
            .iter()
            .map(|(&slot, e)| (slot, e.leaf_commit.clone()))
            .collect();
        for _level in 0..self.ctx.params.depth {
            let mut next_map: BTreeMap<usize, Vec<Ring71Coeff>> = BTreeMap::new();
            for (&child_id, child_c) in &cur_map {
                let branch = child_id % TERNARY_ARITY;
                let parent_id = child_id / TERNARY_ARITY;
                let w = decompose_approx_int_vec(child_c);
                let contrib = mat_mul_vec(&self.ctx.mats.a_int[branch], &w);
                let entry = next_map
                    .entry(parent_id)
                    .or_insert_with(|| vec![Ring71Coeff::ZERO; self.ctx.params.kappa]);
                *entry = vec_add_rings(entry, &contrib);
            }
            cur_map = next_map;
        }
        BleDirectoryRoot {
            root: cur_map
                .remove(&0)
                .unwrap_or_else(|| vec![Ring71Coeff::ZERO; self.ctx.params.kappa]),
        }
    }

    fn witness_at_version(
        &self,
        version: u64,
        root_digest: [u8; 32],
        id: &[u8],
    ) -> Result<BleDecryptionWitness, BleError> {
        let depth = self.ctx.params.depth;
        let k = self.ctx.params.kappa;
        let leaf = |slot: usize| Versions::at(&self.leaf_log, slot, version);
        let (choice_index, slot, entry) = candidate_slots(depth, id)?
            .into_iter()
            .enumerate()
            .find_map(|(choice, slot)| leaf(slot).filter(|e| e.id == id).map(|e| (choice, slot, e)))
            .ok_or(BleError::NotRegistered)?;
        let path_trits = slot_to_path_trits(depth, slot);

        let get_child = |level: usize, child_id: usize| -> Vec<Ring71Coeff> {
            if level == 0 {
                leaf(child_id)
                    .map(|e| e.leaf_commit.clone())
                    .unwrap_or_else(|| vec![Ring71Coeff::ZERO; k])
            } else {
                Versions::at(&self.node_log[level - 1], child_id, version)
                    .cloned()
                    .unwrap_or_else(|| vec![Ring71Coeff::ZERO; k])
            }
        };

        let mut level_siblings = Vec::with_capacity(depth);
        let mut cur_node_id = 0usize;
        for &trit in &path_trits {
            let tree_level = depth - 1 - level_siblings.len();
            let base = cur_node_id * TERNARY_ARITY;
            let sibs = [
                get_child(tree_level, base),
                get_child(tree_level, base + 1),
                get_child(tree_level, base + 2),
            ];
            level_siblings.push(sibs);
            cur_node_id = base + (trit as usize);
        }
        debug_assert_eq!(cur_node_id, slot);

        Ok(BleDecryptionWitness {
            id: id.to_vec(),
            slot,
            choice_index,
            path_trits,
            level_siblings,
            leaf_pk: entry.pk.clone(),
            root_digest,
        })
    }

    /// Extract the `O(L)` local decryption witness for a registered identity at the current root.
    pub fn witness_for(&self, id: &[u8]) -> Result<BleDecryptionWitness, BleError> {
        self.witness_at_version(self.next_version - 1, self.root().digest32(), id)
    }

    /// The witness for `id` at an earlier root, so that a ciphertext made for that root still opens
    /// after later registrations have moved leaves.
    pub fn witness_for_at_root(&self, id: &[u8], root_digest: &[u8; 32]) -> Result<BleDecryptionWitness, BleError> {
        let (version, _) = self.root_history.get(root_digest).ok_or(BleError::UnknownRootVersion)?;
        self.witness_at_version(*version, *root_digest, id)
    }
}

/// Authenticate a [`BleDecryptionWitness`] end-to-end against `ctx`: verifies candidate
/// slot derivation, trit path encoding, active leaf commitment `A_tag G^{-1}(tag) + A_pk G^{-1}(pk)`,
/// and bottom-up ternary tree reconstruction up to `wit.root_digest`.
pub fn verify_witness(
    ctx: &CuckooBleContext,
    wit: &BleDecryptionWitness,
) -> Result<BleDirectoryRoot, BleError> {
    let p = &ctx.params;
    let k = p.kappa;
    let depth = p.depth;
    if wit.choice_index >= CUCKOO_CHOICES
        || wit.path_trits.len() != depth
        || wit.level_siblings.len() != depth
        || wit.leaf_pk.pk.len() != k
        || wit.leaf_pk.pk.iter().all(Ring71Coeff::is_zero)
    {
        return Err(BleError::InvalidWitness);
    }
    let cands = candidate_slots(depth, &wit.id)?;
    if cands[wit.choice_index] != wit.slot {
        return Err(BleError::InvalidWitness);
    }
    let expected_trits = slot_to_path_trits(depth, wit.slot);
    if wit.path_trits != expected_trits {
        return Err(BleError::InvalidWitness);
    }
    let tag = id_to_tag_ring(&wit.id);
    let tag_digits = decompose_leaf_tag(&tag);
    let pk_digits = decompose_leaf_pk_vec(&wit.leaf_pk.pk);
    let expected_leaf = vec_add_rings(
        &mat_mul_vec(&ctx.mats.a_tag, &tag_digits),
        &mat_mul_vec(&ctx.mats.a_pk, &pk_digits),
    );
    let mut cur_expected = expected_leaf;
    for l in (0..depth).rev() {
        let trit = wit.path_trits[l] as usize;
        if trit >= TERNARY_ARITY {
            return Err(BleError::InvalidWitness);
        }
        for b in 0..TERNARY_ARITY {
            if wit.level_siblings[l][b].len() != k {
                return Err(BleError::InvalidWitness);
            }
        }
        if wit.level_siblings[l][trit] != cur_expected {
            return Err(BleError::InvalidWitness);
        }
        let mut parent = vec![Ring71Coeff::ZERO; k];
        for b in 0..TERNARY_ARITY {
            let w_b = decompose_approx_int_vec(&wit.level_siblings[l][b]);
            let contrib = mat_mul_vec(&ctx.mats.a_int[b], &w_b);
            parent = vec_add_rings(&parent, &contrib);
        }
        cur_expected = parent;
    }
    let root = BleDirectoryRoot { root: cur_expected };
    if root.digest32() != wit.root_digest {
        return Err(BleError::InvalidWitness);
    }
    Ok(root)
}

// ---------------------------------------------------------------------------------------------
// Air-Gapped 3-Choice Batched Encryption & Local Decryption

/// Full per-path encryption witness coins retained exclusively for hiding `Phi71LnpLiteZk`
/// proving (zeroized on drop, NEVER exposed unblinded!).
struct PathEncryptWitnessCoins {
    r_nodes: Vec<Vec<Ring71Coeff>>,
    r_enc: Vec<Ring71Coeff>,
    e_tag: Vec<Ring71Coeff>,
    e_int_eff: Vec<Ring71Coeff>,
    e_leaf_eff: Vec<Ring71Coeff>,
    e_enc_eff: Vec<Ring71Coeff>,
    e_d_eff: Ring71Coeff,
}

impl Drop for PathEncryptWitnessCoins {
    fn drop(&mut self) {
        for v in &mut self.r_nodes {
            zeroize_rings(v);
        }
        zeroize_rings(&mut self.r_enc);
        zeroize_rings(&mut self.e_tag);
        zeroize_rings(&mut self.e_int_eff);
        zeroize_rings(&mut self.e_leaf_eff);
        zeroize_rings(&mut self.e_enc_eff);
        self.e_d_eff = Ring71Coeff::ZERO;
    }
}

struct EncryptWitnessCoins {
    paths: Vec<PathEncryptWitnessCoins>,
}

fn encrypt_airgapped_with_coins(
    ctx: &CuckooBleContext,
    root: &BleDirectoryRoot,
    id: &[u8],
    msg32: &[u8; 32],
    seed32: [u8; 32],
) -> Result<(CuckooBleCiphertext, EncryptWitnessCoins), BleError> {
    let p = &ctx.params;
    if root.root.len() != p.kappa {
        return Err(BleError::MalformedKey);
    }
    let k = p.kappa;
    let depth = p.depth;
    let cands = candidate_slots(depth, id)?;
    let tag_ring = id_to_tag_ring(id);
    let tag_digits = decompose_leaf_tag(&tag_ring);
    let mut msg_ring = encode_msg32_nibble4(msg32);
    let int_scale = Fp::new(1u64 << p.drop_bits_int);
    let leaf_scales: [Fp; LEAF_PK_DIGITS] = core::array::from_fn(|d| Fp::new(1u64 << (LEAF_PK_DIGIT_BITS * d as u32)));

    // domain-separate encryption seed from keygen seed.
    let mut enc_seed = {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRGBLE1/ENC-SEED/v2");
        h.absorb(&p.crs_seed);
        h.absorb(&seed32);
        h.digest32()
    };
    let mut rng = XofRng::from_seed(enc_seed);
    zeroize_bytes(&mut enc_seed);

    let mut paths_out: Vec<BlePathCiphertextWire> = Vec::with_capacity(CUCKOO_CHOICES);
    let mut coins_out: Vec<PathEncryptWitnessCoins> = Vec::with_capacity(CUCKOO_CHOICES);

    for &slot in &cands {
        let trits = slot_to_path_trits(depth, slot);
        let mut r_nodes: Vec<Vec<Ring71Coeff>> = Vec::with_capacity(depth + 1);
        for _ in 0..=depth {
            r_nodes.push(sample_short_vec(&mut rng, k, p.eta_r));
        }
        let r_enc = sample_short_vec(&mut rng, k, p.eta_r);

        // Encrypt each top-down internal level `l = 0..depth`.
        let mut c_int_all: Vec<Ring71Coeff> = Vec::with_capacity(depth * TERNARY_ARITY * k);
        let mut e_int_orig: Vec<Ring71Coeff> = Vec::with_capacity(depth * TERNARY_ARITY * k);
        for l in 0..depth {
            let active_branch = trits[l] as usize;
            let r_cur_ntt: Vec<Ring71Ntt> = r_nodes[l].iter().map(Ring71Coeff::to_ntt).collect();
            for branch in 0..TERNARY_ARITY {
                let mut row_c = vec_mul_mat(&r_cur_ntt, &ctx.mats.a_int[branch]);
                let e_b = sample_short_vec(&mut rng, k, p.eta_e);
                if branch == active_branch {
                    for j in 0..k {
                        let shift = scale_ring_fp(&r_nodes[l + 1][j], int_scale);
                        row_c[j] = row_c[j].sub(&shift).add(&e_b[j]);
                    }
                } else {
                    for j in 0..k {
                        row_c[j] = row_c[j].add(&e_b[j]);
                    }
                }
                c_int_all.extend(row_c);
                e_int_orig.extend(e_b);
            }
        }

        // Leaf PK vector: `c_leaf = r_L^T A_pk - r_enc^T G_leaf + e_leaf`.
        let r_last_ntt: Vec<Ring71Ntt> = r_nodes[depth].iter().map(Ring71Coeff::to_ntt).collect();
        let mut c_leaf = vec_mul_mat(&r_last_ntt, &ctx.mats.a_pk);
        let e_leaf_orig = sample_short_vec(&mut rng, k * LEAF_PK_DIGITS, p.eta_e);
        for j in 0..k {
            for dig in 0..LEAF_PK_DIGITS {
                let col = j * LEAF_PK_DIGITS + dig;
                let shift = scale_ring_fp(&r_enc[j], leaf_scales[dig]);
                c_leaf[col] = c_leaf[col].sub(&shift).add(&e_leaf_orig[col]);
            }
        }

        // User PK encryption vector: `c_enc = r_enc^T B + e_enc`.
        let r_enc_ntt: Vec<Ring71Ntt> = r_enc.iter().map(Ring71Coeff::to_ntt).collect();
        let e_enc_orig = sample_short_vec(&mut rng, k, p.eta_e);
        let c_enc = vec_add_rings(&vec_mul_mat(&r_enc_ntt, &ctx.mats.b_pk), &e_enc_orig);

        // Tag term folded directly into `d` (`-(r_L^T A_tag + e_tag) * G_tag^{-1}(tag*)`)!
        let e_tag = sample_short_vec(&mut rng, LEAF_TAG_DIGITS, p.eta_e);
        let c_tag = vec_add_rings(&vec_mul_mat(&r_last_ntt, &ctx.mats.a_tag), &e_tag);
        let tag_mask = dot_rings(&c_tag, &tag_digits);

        // Payload carrier `d = <r_0, root_y> - tag_mask + e_d + encode_nibble4(msg32)`.
        let root_dot = dot_rings(&r_nodes[0], &root.root);
        let e_d_orig = sample_short_ring(&mut rng, p.smudge_bound);
        let d_ring = root_dot.sub(&tag_mask).add(&e_d_orig).add(&msg_ring);

        let c_int_packed = pack_compressed_rings(&c_int_all, p.b_ct_int);
        let c_leaf_packed = pack_compressed_rings(&c_leaf, p.b_ct_leaf);
        let c_enc_packed = pack_compressed_rings(&c_enc, p.b_ct_enc);
        let d_packed = pack_compressed_rings(&[d_ring], p.b_ct_d);

        // Effective short errors absorbing exact `Compress/Decompress` rounding deltas.
        let c_int_hat = unpack_compressed_rings(&c_int_packed, depth * TERNARY_ARITY * k, p.b_ct_int)?;
        let c_leaf_hat = unpack_compressed_rings(&c_leaf_packed, k * LEAF_PK_DIGITS, p.b_ct_leaf)?;
        let c_enc_hat = unpack_compressed_rings(&c_enc_packed, k, p.b_ct_enc)?;
        let d_hat = unpack_compressed_rings(&d_packed, 1, p.b_ct_d)?[0];

        let e_int_eff: Vec<Ring71Coeff> = e_int_orig
            .iter()
            .zip(c_int_hat.iter().zip(c_int_all.iter()))
            .map(|(e, (h, r))| e.add(&h.sub(r)))
            .collect();
        let e_leaf_eff: Vec<Ring71Coeff> = e_leaf_orig
            .iter()
            .zip(c_leaf_hat.iter().zip(c_leaf.iter()))
            .map(|(e, (h, r))| e.add(&h.sub(r)))
            .collect();
        let e_enc_eff: Vec<Ring71Coeff> = e_enc_orig
            .iter()
            .zip(c_enc_hat.iter().zip(c_enc.iter()))
            .map(|(e, (h, r))| e.add(&h.sub(r)))
            .collect();
        let e_d_eff = e_d_orig.add(&d_hat.sub(&d_ring));

        coins_out.push(PathEncryptWitnessCoins {
            r_nodes,
            r_enc,
            e_tag,
            e_int_eff,
            e_leaf_eff,
            e_enc_eff,
            e_d_eff,
        });
        paths_out.push(BlePathCiphertextWire {
            c_int_packed,
            c_leaf_packed,
            c_enc_packed,
            d_packed,
        });
    }
    msg_ring = Ring71Coeff::ZERO;
    core::hint::black_box(&msg_ring);

    let paths: [BlePathCiphertextWire; CUCKOO_CHOICES] =
        paths_out.try_into().expect("exactly 3 Cuckoo paths");
    let ct = CuckooBleCiphertext {
        tier: p.tier,
        depth: p.depth,
        kappa: p.kappa,
        root_digest: root.digest32(),
        tag_digest: id_tag_digest(id),
        paths,
    };
    Ok((ct, EncryptWitnessCoins { paths: coins_out }))
}

/// Encrypt a 32-byte payload `msg32` air-gapped using fresh OS CSPRNG entropy.
pub fn encrypt_airgapped_os(
    ctx: &CuckooBleContext,
    root: &BleDirectoryRoot,
    id: &[u8],
    msg32: &[u8; 32],
) -> Result<CuckooBleCiphertext, BleError> {
    let mut rng = XofRng::from_os().map_err(|_| BleError::Entropy)?;
    let mut seed = [0u8; 32];
    rng.fill(&mut seed);
    let res = encrypt_airgapped(ctx, root, id, msg32, seed);
    zeroize_bytes(&mut seed);
    res
}

/// Encrypt a 32-byte payload `msg32` completely air-gapped (zero directory queries!) to `id` under `root`.
pub fn encrypt_airgapped(
    ctx: &CuckooBleContext,
    root: &BleDirectoryRoot,
    id: &[u8],
    msg32: &[u8; 32],
    seed32: [u8; 32],
) -> Result<CuckooBleCiphertext, BleError> {
    let (ct, _) = encrypt_airgapped_with_coins(ctx, root, id, msg32, seed32)?;
    Ok(ct)
}

/// Decrypt a `DRGBLE1` ciphertext locally using the user's secret key `sk` and authenticated `O(L)`
/// witness `wit` (verifies candidate slot, trits, active leaf, and sibling-to-root path
/// BEFORE decrypting!).
pub fn decrypt_local(
    ctx: &CuckooBleContext,
    sk: &BleUserSecretKey,
    wit: &BleDecryptionWitness,
    ct: &CuckooBleCiphertext,
) -> Result<[u8; 32], BleError> {
    let p = &ctx.params;
    if ct.tier != p.tier || ct.depth != p.depth || ct.kappa != p.kappa {
        return Err(BleError::MalformedCiphertext);
    }
    if sk.s.len() != p.kappa {
        return Err(BleError::MalformedKey);
    }
    if ct.root_digest != wit.root_digest {
        return Err(BleError::RootMismatch);
    }
    if ct.tag_digest != id_tag_digest(&wit.id) {
        return Err(BleError::TagMismatch);
    }
    // authenticate the full witness path and active leaf against `wit.root_digest` first!
    let _verified_root = verify_witness(ctx, wit)?;
    decrypt_path_unchecked(ctx, sk, wit, &ct.paths[wit.choice_index])
}

/// Low-level single-path decryption helper (also used in adversarial corrupted-roommate tests
/// where Bob attempts to decrypt Alice's ciphertext slot without matching Alice's identity tag).
pub fn decrypt_path_unchecked(
    ctx: &CuckooBleContext,
    sk: &BleUserSecretKey,
    wit: &BleDecryptionWitness,
    path_ct: &BlePathCiphertextWire,
) -> Result<[u8; 32], BleError> {
    let p = &ctx.params;
    let k = p.kappa;
    let depth = p.depth;
    let c_int = unpack_compressed_rings(&path_ct.c_int_packed, depth * TERNARY_ARITY * k, p.b_ct_int)?;
    let c_leaf = unpack_compressed_rings(&path_ct.c_leaf_packed, k * LEAF_PK_DIGITS, p.b_ct_leaf)?;
    let c_enc = unpack_compressed_rings(&path_ct.c_enc_packed, k, p.b_ct_enc)?;
    let d_vec = unpack_compressed_rings(&path_ct.d_packed, 1, p.b_ct_d)?;
    let mut acc = d_vec[0];

    // Subtract top-down internal telescoping inner products `<c_l, w_l>`.
    for l in 0..depth {
        for branch in 0..TERNARY_ARITY {
            let off = (l * TERNARY_ARITY + branch) * k;
            let w_b = decompose_approx_int_vec(&wit.level_siblings[l][branch]);
            let term = dot_rings(&c_int[off..off + k], &w_b);
            acc = acc.sub(&term);
        }
    }

    // Subtract leaf PK gadget inner product `<c_leaf, G_leaf^{-1}(pk)>` and user `<c_enc, s_id>`.
    let w_pk = decompose_leaf_pk_vec(&wit.leaf_pk.pk);
    acc = acc.sub(&dot_rings(&c_leaf, &w_pk));
    acc = acc.sub(&dot_rings(&c_enc, &sk.s));

    Ok(decode_msg32_nibble4(&acc))
}

impl CuckooBleCiphertext {
    /// Canonical byte serialization of the full 3-choice `DRGBLE1` ciphertext.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&DRGBLE1_MAGIC);
        out.push(self.tier as u8);
        out.push(self.depth as u8);
        out.extend_from_slice(&(self.kappa as u16).to_le_bytes());
        out.extend_from_slice(&self.root_digest);
        out.extend_from_slice(&self.tag_digest);
        for p in &self.paths {
            out.extend_from_slice(&p.c_int_packed);
            out.extend_from_slice(&p.c_leaf_packed);
            out.extend_from_slice(&p.c_enc_packed);
            out.extend_from_slice(&p.d_packed);
        }
        out
    }

    /// Strict fail-closed deserialization against expected [`CuckooBleParams`].
    pub fn from_bytes(params: &CuckooBleParams, bytes: &[u8]) -> Result<Self, BleError> {
        if bytes.len() != params.ciphertext_wire_bytes() {
            return Err(BleError::MalformedCiphertext);
        }
        if bytes[0..8] != DRGBLE1_MAGIC {
            return Err(BleError::MalformedCiphertext);
        }
        let tier = SecurityTier::from_u8(bytes[8]).ok_or(BleError::MalformedCiphertext)?;
        let depth = bytes[9] as usize;
        let kappa = u16::from_le_bytes([bytes[10], bytes[11]]) as usize;
        if tier != params.tier || depth != params.depth || kappa != params.kappa {
            return Err(BleError::MalformedCiphertext);
        }
        let mut root_digest = [0u8; 32];
        root_digest.copy_from_slice(&bytes[12..44]);
        let mut tag_digest = [0u8; BLE_TAG_DIGEST_BYTES];
        tag_digest.copy_from_slice(&bytes[44..BLE_CT_HEADER_BYTES]);

        let int_len = (depth * TERNARY_ARITY * kappa * DEG71 * (params.b_ct_int as usize)).div_ceil(8);
        let leaf_len = (LEAF_PK_DIGITS * kappa * DEG71 * (params.b_ct_leaf as usize)).div_ceil(8);
        let enc_len = (kappa * DEG71 * (params.b_ct_enc as usize)).div_ceil(8);
        let d_len = (DEG71 * (params.b_ct_d as usize)).div_ceil(8);

        let mut pos = BLE_CT_HEADER_BYTES;
        let mut paths_v = Vec::with_capacity(CUCKOO_CHOICES);
        for _ in 0..CUCKOO_CHOICES {
            let c_int_packed = bytes[pos..pos + int_len].to_vec();
            pos += int_len;
            let c_leaf_packed = bytes[pos..pos + leaf_len].to_vec();
            pos += leaf_len;
            let c_enc_packed = bytes[pos..pos + enc_len].to_vec();
            pos += enc_len;
            let d_packed = bytes[pos..pos + d_len].to_vec();
            pos += d_len;
            // Validate canonical unpack on every path fail-closed.
            let _ = unpack_compressed_rings(&c_int_packed, depth * TERNARY_ARITY * kappa, params.b_ct_int)?;
            let _ = unpack_compressed_rings(&c_leaf_packed, LEAF_PK_DIGITS * kappa, params.b_ct_leaf)?;
            let _ = unpack_compressed_rings(&c_enc_packed, kappa, params.b_ct_enc)?;
            let _ = unpack_compressed_rings(&d_packed, 1, params.b_ct_d)?;
            paths_v.push(BlePathCiphertextWire {
                c_int_packed,
                c_leaf_packed,
                c_enc_packed,
                d_packed,
            });
        }
        debug_assert_eq!(pos, bytes.len());
        Ok(Self {
            tier,
            depth,
            kappa,
            root_digest,
            tag_digest,
            paths: paths_v.try_into().expect("3 paths"),
        })
    }

    /// 32-byte domain-separated digest of the full ciphertext body.
    pub fn body_digest(&self) -> [u8; 32] {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRGBLE1/CT_BODY/v1");
        h.absorb(&self.to_bytes());
        h.digest32()
    }
}

// ---------------------------------------------------------------------------------------------
// Proof-Intermediated Off-Chain DA Escrow (`96 B` On-Chain Anchor + `PikkuFold` Keccak-256)

/// Compact **`96 B`** on-chain anchor (`note_commit[48] || da_root[48]`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OnChainBleAnchor {
    pub note_commit: [u8; 48],
    pub da_root: [u8; 48],
}

impl OnChainBleAnchor {
    pub fn to_bytes(&self) -> [u8; ON_CHAIN_BLE_ANCHOR_BYTES] {
        let mut out = [0u8; ON_CHAIN_BLE_ANCHOR_BYTES];
        out[0..48].copy_from_slice(&self.note_commit);
        out[48..96].copy_from_slice(&self.da_root);
        out
    }

    pub fn from_bytes(bytes: &[u8; ON_CHAIN_BLE_ANCHOR_BYTES]) -> Self {
        let mut note_commit = [0u8; 48];
        let mut da_root = [0u8; 48];
        note_commit.copy_from_slice(&bytes[0..48]);
        da_root.copy_from_slice(&bytes[48..96]);
        Self { note_commit, da_root }
    }
}

/// Hiding `Phi71LnpLiteZk` (`LNP-Lite`) DA escrow receipt accompanying an [`OnChainBleAnchor`],
/// proving in **zero knowledge** (no unblinded projection of a secret) that all 3
/// candidate Cuckoo paths of `ct` encrypt the exact `k_note` opening the hiding Module-LWE note
/// commitment `cm_note_ring` bound inside `anchor.note_commit`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DaEscrowReceipt {
    pub ct_body_digest: [u8; 32],
    /// Module-LWE hiding, Module-SIS binding note commitment `A_note_k * k_bits + A_note_r * r_note`.
    pub cm_note_ring: Vec<Ring71Coeff>,
    /// Three hiding `Phi71LnpLiteZk` proofs (one per candidate Cuckoo path `0, 1, 2`), each binding
    /// both `cm_note_ring` and every ciphertext equation `(c_int, c_leaf, c_enc, d)` of that path!
    pub path_lnp_proofs: [Vec<u8>; CUCKOO_CHOICES],
}

impl DaEscrowReceipt {
    /// Exact total wire bytes across ALL verifier-required receipt fields.
    pub fn wire_bytes(&self) -> usize {
        32 + 4
            + self.cm_note_ring.len() * RING71_WIRE_BYTES
            + 12
            + self.path_lnp_proofs.iter().map(Vec::len).sum::<usize>()
    }

    /// Canonical wire serialization of the full receipt.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(self.wire_bytes());
        out.extend_from_slice(&self.ct_body_digest);
        out.extend_from_slice(&(self.cm_note_ring.len() as u32).to_le_bytes());
        for r in &self.cm_note_ring {
            out.extend_from_slice(&r.to_wire_bytes());
        }
        for p in &self.path_lnp_proofs {
            out.extend_from_slice(&(p.len() as u32).to_le_bytes());
            out.extend_from_slice(p);
        }
        out
    }

    /// Fail-closed canonical deserialization of a [`DaEscrowReceipt`].
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, BleError> {
        if bytes.len() < 36 {
            return Err(BleError::EscrowProofRejected);
        }
        let ct_body_digest: [u8; 32] = bytes[0..32].try_into().unwrap();
        let cm_len = u32::from_le_bytes(bytes[32..36].try_into().unwrap()) as usize;
        if cm_len == 0 || cm_len > 128 {
            return Err(BleError::EscrowProofRejected);
        }
        let mut off = 36usize;
        let cm_bytes = cm_len
            .checked_mul(RING71_WIRE_BYTES)
            .ok_or(BleError::EscrowProofRejected)?;
        if bytes.len() < off.saturating_add(cm_bytes) {
            return Err(BleError::EscrowProofRejected);
        }
        let mut cm_note_ring = Vec::with_capacity(cm_len);
        for chunk in bytes[off..off + cm_bytes].chunks_exact(RING71_WIRE_BYTES) {
            let arr: &[u8; RING71_WIRE_BYTES] = chunk.try_into().unwrap();
            let elem = Ring71Coeff::from_wire_bytes(arr).ok_or(BleError::EscrowProofRejected)?;
            cm_note_ring.push(elem);
        }
        off += cm_bytes;
        let mut proofs = Vec::with_capacity(CUCKOO_CHOICES);
        for _ in 0..CUCKOO_CHOICES {
            if bytes.len() < off.saturating_add(4) {
                return Err(BleError::EscrowProofRejected);
            }
            let plen = u32::from_le_bytes(bytes[off..off + 4].try_into().unwrap()) as usize;
            off += 4;
            if plen == 0 || plen > 512 * 1024 || bytes.len() < off.saturating_add(plen) {
                return Err(BleError::EscrowProofRejected);
            }
            proofs.push(bytes[off..off + plen].to_vec());
            off += plen;
        }
        if off != bytes.len() {
            return Err(BleError::EscrowProofRejected);
        }
        Ok(Self {
            ct_body_digest,
            cm_note_ring,
            path_lnp_proofs: proofs.try_into().expect("3 proofs"),
        })
    }
}

/// 48-byte `TurboSHAKE256` output helper.
fn turboshake_48(domain: &[u8], parts: &[&[u8]]) -> [u8; 48] {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(domain);
    for &p in parts {
        h.absorb_u64(p.len() as u64);
        h.absorb(p);
    }
    let mut out = [0u8; 48];
    h.squeeze(&mut out);
    out
}

/// Deterministic chunked `TurboSHAKE256` balanced binary Merkle DA root (`48 B`) over `ct_bytes`.
pub fn compute_da_root(ct_bytes: &[u8]) -> [u8; 48] {
    let mut level: Vec<[u8; 48]> = if ct_bytes.is_empty() {
        vec![turboshake_48(b"DRGBLE1/DA_LEAF/v1", &[&0u64.to_le_bytes(), &[]])]
    } else {
        ct_bytes
            .chunks(DA_CHUNK_BYTES)
            .enumerate()
            .map(|(idx, chunk)| {
                let idx_le = (idx as u64).to_le_bytes();
                turboshake_48(b"DRGBLE1/DA_LEAF/v1", &[&idx_le, chunk])
            })
            .collect()
    };
    while level.len() > 1 {
        let mut next = Vec::with_capacity(level.len().div_ceil(2));
        for pair in level.chunks(2) {
            let left = &pair[0];
            let right = if pair.len() == 2 { &pair[1] } else { &pair[0] };
            next.push(turboshake_48(b"DRGBLE1/DA_NODE/v1", &[left, right]));
        }
        level = next;
    }
    let len_le = (ct_bytes.len() as u64).to_le_bytes();
    turboshake_48(b"DRGBLE1/DA_ROOT/v1", &[&len_le, &level[0]])
}

/// Encode 32-byte `k_note` into 4 bit-plane `Ring71Coeff` elements `k_b[0..4]` where
/// `k_b[bit].0[nib_idx] in {0, 1}` for `nib_idx in 0..64` and `0` for `64..70`, so
/// `encode_msg32_nibble4(k_note) == Q16*k_b[0] + 2*Q16*k_b[1] + 4*Q16*k_b[2] + (8*Q16 + 1)*k_b[3]`!
fn encode_key_bit_planes(k_note: &[u8; 32]) -> [Ring71Coeff; 4] {
    let mut planes = [[Fp::ZERO; DEG71]; 4];
    for (byte_idx, &byte) in k_note.iter().enumerate() {
        let lo = byte & 0x0F;
        let hi = byte >> 4;
        for b in 0..4usize {
            planes[b][2 * byte_idx] = Fp::new(((lo >> b) & 1) as u64);
            planes[b][2 * byte_idx + 1] = Fp::new(((hi >> b) & 1) as u64);
        }
    }
    core::array::from_fn(|b| Ring71Coeff(planes[b]))
}

/// Derive short Module-LWE blinding vector `r_note` for the hiding `Ring71` note commitment.
fn derive_note_blinders(ctx: &CuckooBleContext, rho: &[u8; 32]) -> Vec<Ring71Coeff> {
    let mut seed = {
        let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
        h.absorb(b"DRGBLE1/NOTE-BLIND/v2");
        h.absorb(&ctx.params.crs_seed);
        h.absorb(rho);
        h.digest32()
    };
    let mut rng = XofRng::from_seed(seed);
    zeroize_bytes(&mut seed);
    sample_short_vec(&mut rng, ctx.mats.note_blinders, ctx.params.eta_r)
}

/// Compute the hiding Module-LWE / binding Module-SIS `Ring71` note commitment
/// `cm_note_ring = A_note_k * k_b + A_note_r * r_note (mod p61)`.
fn compute_note_commit_ring(
    ctx: &CuckooBleContext,
    k_note: &[u8; 32],
    rho: &[u8; 32],
) -> (Vec<Ring71Coeff>, [Ring71Coeff; 4], Vec<Ring71Coeff>) {
    let k_b = encode_key_bit_planes(k_note);
    let r_note = derive_note_blinders(ctx, rho);
    let cm_k = mat_mul_vec(&ctx.mats.a_note_k, &k_b);
    let cm_r = mat_mul_vec(&ctx.mats.a_note_r, &r_note);
    (vec_add_rings(&cm_k, &cm_r), k_b, r_note)
}

fn note_commit_from_ring(
    cm_note_ring: &[Ring71Coeff],
    root: &BleDirectoryRoot,
    id: &[u8],
) -> [u8; 48] {
    let mut cm_bytes = Vec::with_capacity(cm_note_ring.len() * RING71_WIRE_BYTES);
    for r in cm_note_ring {
        cm_bytes.extend_from_slice(&r.to_wire_bytes());
    }
    let root_dig = root.digest32();
    let tag_dig = id_tag_digest(id);
    turboshake_48(b"DRGBLE1/NOTE_COMMIT/v2", &[&cm_bytes, &root_dig, &tag_dig])
}

/// Compute the 48-byte hiding note commitment binding `(k_note, rho, directory_root, id_tag)` via
/// the Module-LWE hiding `Ring71` commitment `cm_note_ring`.
pub fn compute_note_commit(
    ctx: &CuckooBleContext,
    k_note: &[u8; 32],
    rho: &[u8; 32],
    root: &BleDirectoryRoot,
    id: &[u8],
) -> [u8; 48] {
    let (cm_ring, mut k_b, mut r_note) = compute_note_commit_ring(ctx, k_note, rho);
    zeroize_rings(&mut k_b);
    zeroize_rings(&mut r_note);
    note_commit_from_ring(&cm_ring, root, id)
}

fn split_e_d_base256(e_d: &Ring71Coeff) -> (Ring71Coeff, Ring71Coeff) {
    let mut lo = [Fp::ZERO; DEG71];
    let mut hi = [Fp::ZERO; DEG71];
    for i in 0..DEG71 {
        let v = centered_fp(e_d.0[i]);
        let mut q = v.div_euclid(256);
        let mut r = v.rem_euclid(256);
        if r > 128 {
            r -= 256;
            q += 1;
        }
        debug_assert_eq!(r + 256 * q, v);
        lo[i] = fp_from_signed(r);
        hi[i] = fp_from_signed(q);
    }
    (Ring71Coeff(lo), Ring71Coeff(hi))
}

fn build_ble_escrow_lnp_shape(
    params: &CuckooBleParams,
    mats: &CuckooBleMatrices,
) -> Result<LnpLiteShape, BleError> {
    let k = params.kappa;
    let depth = params.depth;
    let eta_r = params.eta_r as u64;
    let eta_e = params.eta_e as u64;
    let err_int = u64::try_from(CuckooBleParams::compress_err_ceil(params.b_ct_int))
        .map_err(|_| BleError::InvalidParams)?;
    let err_leaf = u64::try_from(CuckooBleParams::compress_err_ceil(params.b_ct_leaf))
        .map_err(|_| BleError::InvalidParams)?;
    let err_enc = u64::try_from(CuckooBleParams::compress_err_ceil(params.b_ct_enc))
        .map_err(|_| BleError::InvalidParams)?;
    let err_d = u64::try_from(CuckooBleParams::compress_err_ceil(params.b_ct_d))
        .map_err(|_| BleError::InvalidParams)?;

    let inf_e_int = eta_e.checked_add(err_int).ok_or(BleError::InvalidParams)?;
    let inf_e_leaf = eta_e.checked_add(err_leaf).ok_or(BleError::InvalidParams)?;
    let inf_e_enc = eta_e.checked_add(err_enc).ok_or(BleError::InvalidParams)?;
    let inf_e_d = (params.smudge_bound as u64)
        .checked_add(err_d)
        .ok_or(BleError::InvalidParams)?;
    let inf_e_d_limb = inf_e_d.min(128).max(inf_e_d.saturating_add(128) / 256);

    let short_coins_rings = mats.note_blinders + (depth + 1) * k + k + LEAF_TAG_DIGITS;
    let int_err_rings = depth * TERNARY_ARITY * k;
    let leaf_err_rings = k * LEAF_PK_DIGITS;
    let enc_err_rings = k;

    let segments = [
        LnpSegment { rings: 4, inf: 1 },
        LnpSegment { rings: short_coins_rings, inf: eta_r.max(eta_e) },
        LnpSegment { rings: int_err_rings, inf: inf_e_int },
        LnpSegment { rings: leaf_err_rings, inf: inf_e_leaf },
        LnpSegment { rings: enc_err_rings, inf: inf_e_enc },
        LnpSegment { rings: 2, inf: inf_e_d_limb.max(1) },
    ];
    let mut s_bound_sq = 0u128;
    for seg in &segments {
        let term = (seg.rings as u128)
            .checked_mul(DEG71 as u128)
            .and_then(|c| c.checked_mul((seg.inf as u128) * (seg.inf as u128)))
            .ok_or(BleError::InvalidParams)?;
        s_bound_sq = s_bound_sq.checked_add(term).ok_or(BleError::InvalidParams)?;
    }
    LnpLiteShape::new(params.tier, &segments, s_bound_sq).ok_or(BleError::InvalidParams)
}

fn init_ble_escrow_path_transcript(
    ctx: &CuckooBleContext,
    anchor: &OnChainBleAnchor,
    root: &BleDirectoryRoot,
    id: &[u8],
    ct_body_digest: &[u8; 32],
    cm_note_ring: &[Ring71Coeff],
    choice_idx: usize,
) -> Transcript {
    let mut tr = Transcript::new(b"DRGBLE1/HIDING-ESCROW-LNP/v2");
    tr.absorb_bytes(b"ble/crs", &ctx.params.crs_seed);
    tr.absorb_bytes(b"ble/note-cm", &anchor.note_commit);
    tr.absorb_bytes(b"ble/da-root", &anchor.da_root);
    tr.absorb_bytes(b"ble/dir-root", &root.digest32());
    tr.absorb_bytes(b"ble/tag", &id_tag_digest(id));
    tr.absorb_bytes(b"ble/ct-body", ct_body_digest);
    tr.absorb_bytes(b"ble/choice", &(choice_idx as u64).to_le_bytes());
    let mut cm_bytes = Vec::with_capacity(cm_note_ring.len() * RING71_WIRE_BYTES);
    for r in cm_note_ring {
        cm_bytes.extend_from_slice(&r.to_wire_bytes());
    }
    tr.absorb_bytes(b"ble/cm-note-ring", &cm_bytes);
    tr
}

fn build_ble_escrow_path_statement<T: WordChannel>(
    ctx: &CuckooBleContext,
    root: &BleDirectoryRoot,
    id: &[u8],
    cm_note_ring: &[Ring71Coeff],
    choice_idx: usize,
    path_ct: &BlePathCiphertextWire,
    tr: &mut T,
) -> Result<LnpStatement, BleError> {
    let p = &ctx.params;
    let m = &ctx.mats;
    let k = p.kappa;
    let depth = p.depth;
    let cands = candidate_slots(depth, id)?;
    let trits = slot_to_path_trits(depth, cands[choice_idx]);
    let tag_ring = id_to_tag_ring(id);
    let tag_digits_ntt: Vec<Ring71Ntt> = decompose_leaf_tag(&tag_ring)
        .iter()
        .map(Ring71Coeff::to_ntt)
        .collect();
    let root_ntt: Vec<Ring71Ntt> = root.root.iter().map(Ring71Coeff::to_ntt).collect();

    let c_int_hat = unpack_compressed_rings(&path_ct.c_int_packed, depth * TERNARY_ARITY * k, p.b_ct_int)?;
    let c_leaf_hat = unpack_compressed_rings(&path_ct.c_leaf_packed, k * LEAF_PK_DIGITS, p.b_ct_leaf)?;
    let c_enc_hat = unpack_compressed_rings(&path_ct.c_enc_packed, k, p.b_ct_enc)?;
    let d_hat = unpack_compressed_rings(&path_ct.d_packed, 1, p.b_ct_d)?[0];

    let off_kb = 0usize;
    let off_rnote = 4usize;
    let off_rnodes = off_rnote + m.note_blinders;
    let off_renc = off_rnodes + (depth + 1) * k;
    let off_etag = off_renc + k;
    let off_eint = off_etag + LEAF_TAG_DIGITS;
    let off_eleaf = off_eint + depth * TERNARY_ARITY * k;
    let off_eenc = off_eleaf + k * LEAF_PK_DIGITS;
    let off_ed = off_eenc + k;
    let total_rings = off_ed + 2;

    let one_ntt = Ring71Coeff::one().to_ntt();
    let mut lin_acc = vec![Ring71Acc::ZERO; total_rings];
    let mut rhs_acc = Ring71Acc::ZERO;

    // 1. Hiding note commitment relation: `A_note_k * k_b + A_note_r * r_note == cm_note_ring`.
    for row in 0..m.note_kappa {
        let g = sample_uniform71(tr, b"ble/g-note").to_ntt();
        for j in 0..4 {
            lin_acc[off_kb + j].add_assign(&g.mul(&m.a_note_k[row][j]));
        }
        for j in 0..m.note_blinders {
            lin_acc[off_rnote + j].add_assign(&g.mul(&m.a_note_r[row][j]));
        }
        rhs_acc.add_assign(&g.mul(&cm_note_ring[row].to_ntt()));
    }

    // 2. Internal ternary tree equations for all `depth * 3 * k` entries of `c_int_hat`.
    let neg_int_scale = (Fp::ZERO - Fp::new(1u64 << p.drop_bits_int)).value();
    let neg_int_scale_ntt = Ring71Coeff::constant(Fp::new(neg_int_scale)).to_ntt();
    for l in 0..depth {
        let active_branch = trits[l] as usize;
        for b in 0..TERNARY_ARITY {
            for col in 0..k {
                let idx = (l * TERNARY_ARITY + b) * k + col;
                let g = sample_uniform71(tr, b"ble/g-int").to_ntt();
                for row in 0..k {
                    lin_acc[off_rnodes + l * k + row].add_assign(&g.mul(&m.a_int[b][row][col]));
                }
                if b == active_branch {
                    lin_acc[off_rnodes + (l + 1) * k + col].add_assign(&g.mul(&neg_int_scale_ntt));
                }
                lin_acc[off_eint + idx].add_assign(&g.mul(&one_ntt));
                rhs_acc.add_assign(&g.mul(&c_int_hat[idx].to_ntt()));
            }
        }
    }

    // 3. Leaf PK equations: `r_L^T A_pk - r_enc^T G_leaf + e_leaf_eff == c_leaf_hat`.
    let neg_leaf_scales: [Ring71Ntt; LEAF_PK_DIGITS] = core::array::from_fn(|dig| {
        let s = Fp::ZERO - Fp::new(1u64 << (LEAF_PK_DIGIT_BITS * dig as u32));
        Ring71Coeff::constant(s).to_ntt()
    });
    for j in 0..k {
        for dig in 0..LEAF_PK_DIGITS {
            let col = j * LEAF_PK_DIGITS + dig;
            let g = sample_uniform71(tr, b"ble/g-leaf").to_ntt();
            for row in 0..k {
                lin_acc[off_rnodes + depth * k + row].add_assign(&g.mul(&m.a_pk[row][col]));
            }
            lin_acc[off_renc + j].add_assign(&g.mul(&neg_leaf_scales[dig]));
            lin_acc[off_eleaf + col].add_assign(&g.mul(&one_ntt));
            rhs_acc.add_assign(&g.mul(&c_leaf_hat[col].to_ntt()));
        }
    }

    // 4. User PK equations: `r_enc^T B + e_enc_eff == c_enc_hat`.
    for col in 0..k {
        let g = sample_uniform71(tr, b"ble/g-enc").to_ntt();
        for row in 0..k {
            lin_acc[off_renc + row].add_assign(&g.mul(&m.b_pk[row][col]));
        }
        lin_acc[off_eenc + col].add_assign(&g.mul(&one_ntt));
        rhs_acc.add_assign(&g.mul(&c_enc_hat[col].to_ntt()));
    }

    // 5. Payload carrier equation `d_hat` constraining `encode_msg32_nibble4(k_note)` linearly via `k_b[0..4]`!
    let g_d_coeff = sample_uniform71(tr, b"ble/g-d");
    let g_d = g_d_coeff.to_ntt();
    let neg_g_d = Ring71Coeff::ZERO.sub(&g_d_coeff).to_ntt();
    for row in 0..k {
        lin_acc[off_rnodes + row].add_assign(&g_d.mul(&root_ntt[row]));
    }
    for d in 0..LEAF_TAG_DIGITS {
        let neg_gd_td = neg_g_d.mul(&tag_digits_ntt[d]).reduce().to_ntt();
        for row in 0..k {
            lin_acc[off_rnodes + depth * k + row].add_assign(&neg_gd_td.mul(&m.a_tag[row][d]));
        }
        lin_acc[off_etag + d].add_assign(&neg_gd_td.mul(&one_ntt));
    }
    lin_acc[off_ed].add_assign(&g_d.mul(&one_ntt));
    let scale256_ntt = Ring71Coeff::constant(Fp::new(256)).to_ntt();
    lin_acc[off_ed + 1].add_assign(&g_d.mul(&scale256_ntt));
    let q16 = (P - 1) / 16;
    let nibble_scalars = [
        Ring71Coeff::constant(Fp::new(q16)).to_ntt(),
        Ring71Coeff::constant(Fp::new(2 * q16)).to_ntt(),
        Ring71Coeff::constant(Fp::new(4 * q16)).to_ntt(),
        Ring71Coeff::constant(Fp::new(8 * q16 + 1)).to_ntt(),
    ];
    for plane in 0..4 {
        lin_acc[off_kb + plane].add_assign(&g_d.mul(&nibble_scalars[plane]));
    }
    rhs_acc.add_assign(&g_d.mul(&d_hat.to_ntt()));

    // 6. Enforce zero padding in `k_b[0..4]` coefficients `64..70` via one randomized trace check.
    let mut pad_weights = vec![Fp::ZERO; total_rings * DEG71];
    let pad_chal = sample_uniform71(tr, b"ble/kb-pad");
    for plane in 0..4 {
        for c in 64..DEG71 {
            pad_weights[plane * DEG71 + c] = pad_chal.0[plane * 6 + (c - 64)];
        }
    }

    let lin: Vec<Ring71Ntt> = lin_acc.into_iter().map(|a| a.reduce().to_ntt()).collect();
    Ok(LnpStatement {
        lin,
        rhs: rhs_acc.reduce(),
        traces: vec![(pad_weights, Fp::ZERO)],
    })
}

/// Proof-intermediated off-chain DA escrow using hiding `Phi71LnpLiteZk` (`LNP-Lite`) over all
/// 3 Cuckoo ciphertext paths and the Module-LWE hiding `Ring71` note commitment.
pub struct DaIntermediatedBleEscrow;

impl DaIntermediatedBleEscrow {
    /// Encrypt `k_note` air-gapped to `id` under non-empty `root`, build the `96 B`
    /// [`OnChainBleAnchor`], and generate a hiding `Phi71LnpLiteZk` escrow receipt proving
    /// consistency of `note_commit` and ALL 3 ciphertext paths with zero unblinded projections!
    pub fn prove(
        ctx: &CuckooBleContext,
        root: &BleDirectoryRoot,
        id: &[u8],
        k_note: &[u8; 32],
        rho: &[u8; 32],
        enc_seed: [u8; 32],
    ) -> Result<(OnChainBleAnchor, CuckooBleCiphertext, DaEscrowReceipt), BleError> {
        if root.root.len() != ctx.params.kappa || root.root.iter().all(Ring71Coeff::is_zero) {
            return Err(BleError::UnregisteredRecipient);
        }
        let (ct, coins) = encrypt_airgapped_with_coins(ctx, root, id, k_note, enc_seed)?;
        let ct_bytes = ct.to_bytes();
        let da_root = compute_da_root(&ct_bytes);
        let (cm_note_ring, mut k_b, mut r_note) = compute_note_commit_ring(ctx, k_note, rho);
        let note_commit = note_commit_from_ring(&cm_note_ring, root, id);
        let anchor = OnChainBleAnchor {
            note_commit,
            da_root,
        };
        let ct_body_digest = ct.body_digest();

        let shape = ctx.escrow_lnp_shape();
        let crs = ctx.escrow_lnp_crs();
        let mut path_proofs = Vec::with_capacity(CUCKOO_CHOICES);

        for choice_idx in 0..CUCKOO_CHOICES {
            let pc = &coins.paths[choice_idx];
            let mut s = Vec::with_capacity(shape.s_rings);
            s.extend_from_slice(&k_b);
            s.extend_from_slice(&r_note);
            for lvl in &pc.r_nodes {
                s.extend_from_slice(lvl);
            }
            s.extend_from_slice(&pc.r_enc);
            s.extend_from_slice(&pc.e_tag);
            s.extend_from_slice(&pc.e_int_eff);
            s.extend_from_slice(&pc.e_leaf_eff);
            s.extend_from_slice(&pc.e_enc_eff);
            let (e_d_lo, e_d_hi) = split_e_d_base256(&pc.e_d_eff);
            s.push(e_d_lo);
            s.push(e_d_hi);

            let mut tr = init_ble_escrow_path_transcript(
                ctx,
                &anchor,
                root,
                id,
                &ct_body_digest,
                &cm_note_ring,
                choice_idx,
            );
            let mut prove_seed = {
                let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
                h.absorb(b"DRGBLE1/ESCROW-LNP-RNG/v2");
                h.absorb(&enc_seed);
                h.absorb(rho);
                h.absorb_u64(choice_idx as u64);
                h.digest32()
            };
            let mut rng = XofRng::from_seed(prove_seed);
            zeroize_bytes(&mut prove_seed);

            let res = prove_lnp_lite(
                crs,
                shape,
                &mut tr,
                &s,
                |ch| {
                    build_ble_escrow_path_statement(
                        ctx,
                        root,
                        id,
                        &cm_note_ring,
                        choice_idx,
                        &ct.paths[choice_idx],
                        ch,
                    )
                    .expect("valid honest ciphertext path")
                },
                &mut rng,
            );
            zeroize_rings(&mut s);
            let (proof, _) = res.map_err(|_| BleError::EscrowProofRejected)?;
            path_proofs.push(proof.to_bytes(shape));
        }
        zeroize_rings(&mut k_b);
        zeroize_rings(&mut r_note);

        let receipt = DaEscrowReceipt {
            ct_body_digest,
            cm_note_ring,
            path_lnp_proofs: path_proofs.try_into().expect("3 proofs"),
        };
        Ok((anchor, ct, receipt))
    }

    /// Fail-closed verification of `(anchor, ct_bytes, receipt)` against `(root, id)`:
    /// 1. Reject zeroed Nomad sentinel anchors and empty/all-zero directory roots.
    /// 2. Check exact ciphertext byte length & magic FIRST BEFORE DA Merkle hashing.
    /// 3. Verify `compute_da_root(ct_bytes) == anchor.da_root`, canonical ciphertext parse, root &
    ///    384-bit tag match, `ct_body_digest`, and `anchor.note_commit == H(cm_note_ring, root, id)`.
    /// 4. Verify all 3 hiding `Phi71LnpLiteZk` path proofs constraining `cm_note_ring` AND all
    ///    3 paths of `ct`.
    pub fn verify(
        ctx: &CuckooBleContext,
        root: &BleDirectoryRoot,
        id: &[u8],
        anchor: &OnChainBleAnchor,
        ct_bytes: &[u8],
        receipt: &DaEscrowReceipt,
    ) -> Result<CuckooBleCiphertext, BleError> {
        if anchor.note_commit == [0u8; 48] || anchor.da_root == [0u8; 48] {
            return Err(BleError::ZeroAnchorRejected);
        }
        if root.root.len() != ctx.params.kappa || root.root.iter().all(Ring71Coeff::is_zero) {
            return Err(BleError::UnregisteredRecipient);
        }
        // enforce exact fixed ciphertext length & magic BEFORE DA Merkle hashing!
        if ct_bytes.len() != ctx.params.ciphertext_wire_bytes()
            || &ct_bytes[0..8] != &DRGBLE1_MAGIC
        {
            return Err(BleError::MalformedCiphertext);
        }
        if compute_da_root(ct_bytes) != anchor.da_root {
            return Err(BleError::DaRootMismatch);
        }
        let ct = CuckooBleCiphertext::from_bytes(&ctx.params, ct_bytes)?;
        if ct.root_digest != root.digest32() {
            return Err(BleError::RootMismatch);
        }
        if ct.tag_digest != id_tag_digest(id) {
            return Err(BleError::TagMismatch);
        }
        if ct.body_digest() != receipt.ct_body_digest {
            return Err(BleError::EscrowProofRejected);
        }
        if receipt.cm_note_ring.len() != ctx.mats.note_kappa {
            return Err(BleError::EscrowProofRejected);
        }
        if note_commit_from_ring(&receipt.cm_note_ring, root, id) != anchor.note_commit {
            return Err(BleError::NoteCommitMismatch);
        }

        let shape = ctx.escrow_lnp_shape();
        let crs = ctx.escrow_lnp_crs();
        for choice_idx in 0..CUCKOO_CHOICES {
            let proof = LnpLiteProof::from_bytes(shape, &receipt.path_lnp_proofs[choice_idx])
                .ok_or(BleError::EscrowProofRejected)?;
            let mut tr = init_ble_escrow_path_transcript(
                ctx,
                anchor,
                root,
                id,
                &receipt.ct_body_digest,
                &receipt.cm_note_ring,
                choice_idx,
            );
            let mut stmt_err = false;
            let ver_res = verify_lnp_lite(
                crs,
                shape,
                &mut tr,
                |ch| match build_ble_escrow_path_statement(
                    ctx,
                    root,
                    id,
                    &receipt.cm_note_ring,
                    choice_idx,
                    &ct.paths[choice_idx],
                    ch,
                ) {
                    Ok(st) => st,
                    Err(_) => {
                        stmt_err = true;
                        LnpStatement {
                            lin: vec![Ring71Coeff::ZERO.to_ntt(); shape.s_rings],
                            rhs: Ring71Coeff::one(),
                            traces: Vec::new(),
                        }
                    }
                },
                &proof,
            );
            if stmt_err || ver_res.is_err() {
                return Err(BleError::EscrowProofRejected);
            }
        }
        Ok(ct)
    }

    /// Registry-enforced verification: verifies BOTH the hiding DA escrow receipt AND a
    /// valid non-empty registered-leaf witness proving `id` is actually registered under `root`
    /// with a non-zero public key before funds lock!
    pub fn verify_with_registration(
        ctx: &CuckooBleContext,
        root: &BleDirectoryRoot,
        id: &[u8],
        reg_witness: &BleDecryptionWitness,
        anchor: &OnChainBleAnchor,
        ct_bytes: &[u8],
        receipt: &DaEscrowReceipt,
    ) -> Result<CuckooBleCiphertext, BleError> {
        if reg_witness.id.as_slice() != id || reg_witness.root_digest != root.digest32() {
            return Err(BleError::UnregisteredRecipient);
        }
        let verified_root = verify_witness(ctx, reg_witness).map_err(|_| BleError::UnregisteredRecipient)?;
        if verified_root != *root {
            return Err(BleError::UnregisteredRecipient);
        }
        Self::verify(ctx, root, id, anchor, ct_bytes, receipt)
    }
}

// ---------------------------------------------------------------------------------------------
// Unit, Benchmark & Adversarial Refuter Tests

#[cfg(test)]
mod tests {
    use std::time::Instant;

    use super::*;

    const IEEE_SP26_BASELINE_BYTES: usize = 7 * 1024 * 1024; // 7.0 MiB baseline

    #[test]
    fn adps16_bkz_gate_and_70x_compression_vs_7mb_baseline() {
        // 1. Negative anti-cheat gate: over-stretched `kappa = 8` (`560` dims) at `p61, eta = 4`
        //    MUST collapse below BKZ-30!
        let broken_beta = estimate_lwe_usvp_bkz_blocksize(
            8 * DEG71,
            3 * 8 * DEG71,
            P as u128,
            uniform_lwe_sigma(4),
        );
        assert!(
            broken_beta < 30,
            "Over-stretched p61 kappa=8 eta=4 must collapse below beta=30, got {broken_beta}"
        );

        // 2. Real Standard128 parameters at L = 10 (`3^10 = 59,049` slots) and L = 12 (`531,441` slots).
        let seed = [0x42u8; 32];
        let p10 = CuckooBleParams::standard128(10, seed).expect("L=10 Standard128 params");
        let p12 = CuckooBleParams::standard128(12, seed).expect("L=12 Standard128 params");

        assert!(p10.keygen_beta >= 490, "keygen_beta={} < 490", p10.keygen_beta);
        assert!(p10.enc_beta >= 490, "enc_beta={} < 490", p10.enc_beta);
        assert!(p10.leaf_beta >= 490, "leaf_beta={} < 490", p10.leaf_beta);
        assert!(p10.quantum_core_svp_bits() >= 129.8);
        assert!(p10.sis_rank_required <= p10.kappa);
        assert!(p10.total_worst_case_det_noise() < NIBBLE4_DECODE_RADIUS);
        assert!(p12.total_worst_case_det_noise() < NIBBLE4_DECODE_RADIUS);

        // 3. Measure exact live wire sizes & runtime benchmarks at L = 10 (`59,049` slots)!
        let ctx = CuckooBleContext::new(p10).expect("context");
        let mut curator = CuckooBleCurator::new(ctx.clone());
        let (sk, pk) = keygen_with_seed(&ctx, [0x11u8; 32]);

        let t0 = Instant::now();
        let reg = curator.register(b"alice@dregg.net", &pk).expect("register");
        let reg_ms = t0.elapsed().as_secs_f64() * 1000.0;

        let t1 = Instant::now();
        let wit = curator.witness_for(b"alice@dregg.net").expect("witness");
        let wit_ms = t1.elapsed().as_secs_f64() * 1000.0;

        let msg32 = *b"DRGBLE1-airgapped-256bit-secret!";
        let rho = [0x99u8; 32];

        let t2 = Instant::now();
        let ct = encrypt_airgapped(&ctx, &reg.root, b"alice@dregg.net", &msg32, [0x22u8; 32])
            .expect("encrypt_airgapped");
        let enc_ms = t2.elapsed().as_secs_f64() * 1000.0;
        let ct_bytes = ct.to_bytes();
        assert_eq!(ct_bytes.len(), p10.ciphertext_wire_bytes());

        let t3 = Instant::now();
        let dec = decrypt_local(&ctx, &sk, &wit, &ct).expect("decrypt_local");
        let dec_ms = t3.elapsed().as_secs_f64() * 1000.0;
        assert_eq!(dec, msg32, "exact 256-bit deterministic decryption roundtrip");

        // 4. Proof-intermediated off-chain DA escrow (`96 B` on-chain anchor + `PikkuFold` Keccak256).
        let t4 = Instant::now();
        let (anchor, _ct2, receipt) = DaIntermediatedBleEscrow::prove(
            &ctx,
            &reg.root,
            b"alice@dregg.net",
            &msg32,
            &rho,
            [0x22u8; 32],
        )
        .expect("da escrow prove");
        let prove_ms = t4.elapsed().as_secs_f64() * 1000.0;

        let t5 = Instant::now();
        let verified_ct = DaIntermediatedBleEscrow::verify(
            &ctx,
            &reg.root,
            b"alice@dregg.net",
            &anchor,
            &ct_bytes,
            &receipt,
        )
        .expect("da escrow verify");
        let verify_ms = t5.elapsed().as_secs_f64() * 1000.0;
        assert_eq!(decrypt_local(&ctx, &sk, &wit, &verified_ct).unwrap(), msg32);

        let anchor_bytes = anchor.to_bytes().len();
        let receipt_bytes = receipt.wire_bytes();
        assert_eq!(DaEscrowReceipt::from_bytes(&receipt.to_bytes()).unwrap(), receipt);
        assert_eq!(anchor_bytes, ON_CHAIN_BLE_ANCHOR_BYTES);
        let onchain_ratio = (IEEE_SP26_BASELINE_BYTES as f64) / (anchor_bytes as f64);
        let full_receipt_ratio =
            (IEEE_SP26_BASELINE_BYTES as f64) / ((anchor_bytes + receipt_bytes) as f64);
        let raw_ratio = (IEEE_SP26_BASELINE_BYTES as f64) / (ct_bytes.len() as f64);
        assert!(onchain_ratio > 70_000.0, "expected >70,000x on-chain compression, got {onchain_ratio:.1}x");
        assert!(
            full_receipt_ratio > 15.0,
            "expected >15x compression including full hiding 3-path LNP-Lite receipt, got {full_receipt_ratio:.1}x"
        );
        assert!(raw_ratio > 3.5, "expected >3.5x raw Ring71 compression vs 7MB, got {raw_ratio:.2}x");

        eprintln!(
            "[DRGBLE1 Standard128 L=10 (59,049 slots)] kappa={} eta={} beta=({},{},{}) ({:.1}b qu) sis_req={} | \
             raw_ct={} B ({:.1} KiB, {:.2}x vs 7MiB) | L=12_raw_ct={} B ({:.1} KiB) | \
             on_chain_anchor={} B ({:.0}x vs 7MiB) | hiding_lnp_receipt={} B ({:.1}x incl. receipt) | \
             reg={:.2}ms wit={:.2}ms enc={:.2}ms dec={:.2}ms da_prove={:.2}ms da_verify={:.2}ms",
            p10.kappa,
            p10.eta_r,
            p10.keygen_beta,
            p10.enc_beta,
            p10.leaf_beta,
            p10.quantum_core_svp_bits(),
            p10.sis_rank_required,
            ct_bytes.len(),
            ct_bytes.len() as f64 / 1024.0,
            raw_ratio,
            p12.ciphertext_wire_bytes(),
            p12.ciphertext_wire_bytes() as f64 / 1024.0,
            anchor_bytes,
            onchain_ratio,
            receipt_bytes,
            full_receipt_ratio,
            reg_ms,
            wit_ms,
            enc_ms,
            dec_ms,
            prove_ms,
            verify_ms,
        );
    }

    #[test]
    fn cuckoo_evictions_and_corrupted_roommate_isolation() {
        // Depth 5 => `3^5 = 243` slots; registering 215 users (~88.5% occupancy!) triggers dozens
        // of real multi-step 3-choice Cuckoo evictions AND populates Alice's roommate candidate slots.
        let ctx = CuckooBleContext::standard128(5, [0x7Au8; 32]).expect("L=5 Standard128 context");
        let mut curator = CuckooBleCurator::new(ctx.clone());

        let mut keys: BTreeMap<Vec<u8>, (BleUserSecretKey, BleUserPublicKey)> = BTreeMap::new();

        // Register target Alice first.
        let alice_id = b"alice@dregg.net".to_vec();
        let (sk_alice, pk_alice) = keygen_with_seed(&ctx, [0xA1u8; 32]);
        curator.register(&alice_id, &pk_alice).expect("register alice");
        keys.insert(alice_id.clone(), (sk_alice, pk_alice));

        // Register 214 additional users to push occupancy to 215/243 = 88.5% with real Cuckoo kicks.
        for idx in 0u32..214u32 {
            let uid = format!("user-{idx:04}@dregg.net").into_bytes();
            let mut kseed = [0u8; 32];
            kseed[0..4].copy_from_slice(&idx.to_le_bytes());
            kseed[4] = 0x5E;
            let (sk_u, pk_u) = keygen_with_seed(&ctx, kseed);
            curator.register(&uid, &pk_u).expect("register user");
            keys.insert(uid, (sk_u, pk_u));
        }

        assert_eq!(curator.len(), 215);
        assert!(
            curator.total_evictions() >= 15,
            "expected >= 15 real 3-choice Cuckoo evictions at 88.5% occupancy, got {}",
            curator.total_evictions()
        );

        // Verify incremental delta root matches full bottom-up recomputation bit-for-bit!
        let inc_root = curator.root();
        let full_root = curator.full_recommit_root();
        assert_eq!(inc_root, full_root, "incremental O(L) delta root must match full recomputation");

        // Encrypt air-gapped to Alice under the final post-eviction root.
        let msg32 = *b"Alice-only-secret-32byte-message";
        let ct = encrypt_airgapped(&ctx, &inc_root, &alice_id, &msg32, [0x55u8; 32])
            .expect("encrypt to alice");

        // Alice decrypts cleanly even if she was evicted to another candidate choice during fills!
        let wit_alice = curator.witness_for(&alice_id).expect("alice witness");
        let (sk_alice_ref, _) = keys.get(&alice_id).expect("alice key");
        let dec_alice = decrypt_local(&ctx, sk_alice_ref, &wit_alice, &ct).expect("alice decrypt");
        assert_eq!(dec_alice, msg32, "Alice must decrypt identically after Cuckoo evictions");

        // Corrupted roommate isolation: inspect Alice's OTHER two Cuckoo candidate slots!
        let alice_cands = candidate_slots(5, &alice_id).expect("cands");
        let mut roommates_tested = 0usize;
        for (choice_idx, &slot) in alice_cands.iter().enumerate() {
            if choice_idx == wit_alice.choice_index {
                continue;
            }
            if let Some(roommate_id) = curator.occupant_at(slot) {
                let roommate_id_vec = roommate_id.to_vec();
                let wit_bob = curator.witness_for(&roommate_id_vec).expect("bob witness");
                let (sk_bob, _) = keys.get(&roommate_id_vec).expect("bob key");
                // Standard API rejects Bob immediately on identity tag mismatch:
                assert_eq!(
                    decrypt_local(&ctx, sk_bob, &wit_bob, &ct),
                    Err(BleError::TagMismatch)
                );
                // Even if corrupted Bob bypasses tag check and runs raw path decryption on Alice's
                // ciphertext branch `ct.paths[choice_idx]` using Bob's full `(sk_bob, wit_bob)`,
                // the `u_tag * (G^{-1}(tag_bob) - G^{-1}(tag_alice))` term hides `msg32` completely!
                let bob_raw = decrypt_path_unchecked(&ctx, sk_bob, &wit_bob, &ct.paths[choice_idx])
                    .expect("raw path decrypt");
                assert_ne!(
                    bob_raw, msg32,
                    "corrupted roommate at slot {slot} must NEVER recover Alice's plaintext!"
                );
                roommates_tested += 1;
            }
        }
        assert!(
            roommates_tested >= 1,
            "at 88.5% load factor at least one of Alice's other 2 candidate slots must hold a roommate"
        );
        eprintln!(
            "[DRGBLE1 Cuckoo Isolation] 215/243 users (88.5% load), total_evictions={}, \
             alice_choice={}, roommates_tested={} (all isolated!)",
            curator.total_evictions(),
            wit_alice.choice_index,
            roommates_tested
        );
    }

    #[test]
    fn da_intermediated_escrow_catches_garbage_ct_and_wrong_root() {
        let ctx = CuckooBleContext::standard128(6, [0x33u8; 32]).expect("L=6 Standard128 context");
        let mut curator = CuckooBleCurator::new(ctx.clone());
        let (sk_alice, pk_alice) = keygen_with_seed(&ctx, [0x12u8; 32]);
        let reg1 = curator.register(b"alice@dregg.net", &pk_alice).expect("register alice");
        let wit_alice = curator.witness_for(b"alice@dregg.net").expect("alice witness");

        let k_note = *b"note-key-32-bytes-grief-free-ok!";
        let rho = [0x77u8; 32];
        let (anchor, ct, receipt) = DaIntermediatedBleEscrow::prove(
            &ctx,
            &reg1.root,
            b"alice@dregg.net",
            &k_note,
            &rho,
            [0x88u8; 32],
        )
        .expect("honest DA escrow prove");
        let ct_bytes = ct.to_bytes();

        // 1. Honest verification succeeds and decrypts to exact `k_note`.
        let verified_ct = DaIntermediatedBleEscrow::verify_with_registration(
            &ctx,
            &reg1.root,
            b"alice@dregg.net",
            &wit_alice,
            &anchor,
            &ct_bytes,
            &receipt,
        )
        .expect("honest DA escrow verify_with_registration");
        let recovered_k = decrypt_local(&ctx, &sk_alice, &wit_alice, &verified_ct).expect("decrypt");
        assert_eq!(recovered_k, k_note);
        assert_eq!(
            compute_note_commit(&ctx, &recovered_k, &rho, &reg1.root, b"alice@dregg.net"),
            anchor.note_commit
        );

        // 2. Reject 1-bit tampered `ct_bytes` (DA root mismatch).
        let mut bad_ct = ct_bytes.clone();
        bad_ct[100] ^= 0x01;
        assert_eq!(
            DaIntermediatedBleEscrow::verify(&ctx, &reg1.root, b"alice@dregg.net", &anchor, &bad_ct, &receipt),
            Err(BleError::DaRootMismatch)
        );

        // 2b. oversized ciphertext rejected BEFORE DA Merkle hashing!
        let oversized = vec![0xABu8; ct_bytes.len() + 4096];
        let oversized_anchor = OnChainBleAnchor {
            note_commit: anchor.note_commit,
            da_root: compute_da_root(&oversized),
        };
        assert_eq!(
            DaIntermediatedBleEscrow::verify(
                &ctx,
                &reg1.root,
                b"alice@dregg.net",
                &oversized_anchor,
                &oversized,
                &receipt
            ),
            Err(BleError::MalformedCiphertext)
        );

        // 3. Reject garbage ciphertext bytes even if `anchor.da_root` is recomputed to match garbage!
        let garbage = vec![0xABu8; ct_bytes.len()];
        let garbage_anchor = OnChainBleAnchor {
            note_commit: anchor.note_commit,
            da_root: compute_da_root(&garbage),
        };
        assert_eq!(
            DaIntermediatedBleEscrow::verify(
                &ctx,
                &reg1.root,
                b"alice@dregg.net",
                &garbage_anchor,
                &garbage,
                &receipt
            ),
            Err(BleError::MalformedCiphertext)
        );

        // 3b. A fresh proof for a wrong ciphertext:
        //     Attacker creates a valid canonical `ctWrong` encrypting `kWrong != k_note` under the
        //     same `(root, id)`, builds a matching `anchorWrong = (victim.note_commit, da_root(ctWrong))`,
        //     AND runs the real `prove_lnp_lite` prover to generate a BRAND-NEW FRESH proof for
        //     `(victim.cm_note_ring, ctWrong)` using `kWrong`'s real encryption coins (and even
        //     trying the all-zero witness!). `DaIntermediatedBleEscrow::verify` MUST REJECT BOTH!
        let k_wrong = [0xFFu8; 32];
        let (wrong_ct, wrong_coins) =
            encrypt_airgapped_with_coins(&ctx, &reg1.root, b"alice@dregg.net", &k_wrong, [0xEEu8; 32])
                .expect("wrong ct");
        let wrong_ct_bytes = wrong_ct.to_bytes();
        let wrong_ct_anchor = OnChainBleAnchor {
            note_commit: anchor.note_commit,
            da_root: compute_da_root(&wrong_ct_bytes),
        };
        // (i) Replayed receipt rejected:
        assert_eq!(
            DaIntermediatedBleEscrow::verify(
                &ctx,
                &reg1.root,
                b"alice@dregg.net",
                &wrong_ct_anchor,
                &wrong_ct_bytes,
                &receipt
            ),
            Err(BleError::EscrowProofRejected)
        );
        // (ii) Fresh honest `DaIntermediatedBleEscrow::prove` for `k_wrong` (`ctWrong`) MUST fail
        //      against victim's `anchor.note_commit` (`NoteCommitMismatch`), AND splicing victim's
        //      `cm_note_ring` into `wrong_receipt` MUST fail LNP-Lite verification!
        let (wrong_anchor_honest, wrong_ct_honest, wrong_receipt_honest) =
            DaIntermediatedBleEscrow::prove(&ctx, &reg1.root, b"alice@dregg.net", &k_wrong, &rho, [0x77; 32])
                .expect("honest prove for k_wrong");
        let wrong_ct_honest_bytes = wrong_ct_honest.to_bytes();
        let spliced_anchor = OnChainBleAnchor {
            note_commit: anchor.note_commit,
            da_root: wrong_anchor_honest.da_root,
        };
        assert_eq!(
            DaIntermediatedBleEscrow::verify(
                &ctx,
                &reg1.root,
                b"alice@dregg.net",
                &spliced_anchor,
                &wrong_ct_honest_bytes,
                &wrong_receipt_honest
            ),
            Err(BleError::NoteCommitMismatch),
            "honest escrow proof for k_wrong MUST fail victim note_commit check!"
        );
        let mut spliced_receipt = wrong_receipt_honest.clone();
        spliced_receipt.cm_note_ring = receipt.cm_note_ring.clone();
        assert_eq!(
            DaIntermediatedBleEscrow::verify(
                &ctx,
                &reg1.root,
                b"alice@dregg.net",
                &spliced_anchor,
                &wrong_ct_honest_bytes,
                &spliced_receipt
            ),
            Err(BleError::EscrowProofRejected),
            "splicing victim cm_note_ring into k_wrong's proof MUST fail LNP-Lite verification!"
        );

        // (iii) Explicitly forged `LNP-Lite` proofs (`prove_lnp_lite_tampered` bypassing honest
        //       prover constraint assert) for `ctWrong` with all-zero witness AND with `ctWrong`'s
        //       real encryption coins against victim's `cm_note_ring` MUST both be rejected!
        let shape = ctx.escrow_lnp_shape();
        let crs = ctx.escrow_lnp_crs();
        let forge_tamper = dsig_lattice_pcs::lnp_lite::LnpTamper {
            skip_bounds: true,
            ..Default::default()
        };
        let wrong_body = wrong_ct.body_digest();
        let mut forged_proofs = Vec::with_capacity(CUCKOO_CHOICES);
        for choice_idx in 0..CUCKOO_CHOICES {
            let zero_s = vec![Ring71Coeff::ZERO; shape.s_rings];
            let mut tr = init_ble_escrow_path_transcript(
                &ctx,
                &wrong_ct_anchor,
                &reg1.root,
                b"alice@dregg.net",
                &wrong_body,
                &receipt.cm_note_ring,
                choice_idx,
            );
            let mut rng = XofRng::from_seed([0x99u8; 32]);
            let (p, _) = dsig_lattice_pcs::lnp_lite::prove_lnp_lite_tampered(
                crs,
                shape,
                &mut tr,
                &zero_s,
                |ch| {
                    build_ble_escrow_path_statement(
                        &ctx,
                        &reg1.root,
                        b"alice@dregg.net",
                        &receipt.cm_note_ring,
                        choice_idx,
                        &wrong_ct.paths[choice_idx],
                        ch,
                    )
                    .unwrap()
                },
                &mut rng,
                &forge_tamper,
            )
            .expect("freshly generate forged LNP-Lite proof on unsatisfied witness");
            forged_proofs.push(p.to_bytes(shape));
        }
        let forged_zero_receipt = DaEscrowReceipt {
            ct_body_digest: wrong_body,
            cm_note_ring: receipt.cm_note_ring.clone(),
            path_lnp_proofs: forged_proofs.try_into().unwrap(),
        };
        assert_eq!(
            DaIntermediatedBleEscrow::verify(
                &ctx,
                &reg1.root,
                b"alice@dregg.net",
                &wrong_ct_anchor,
                &wrong_ct_bytes,
                &forged_zero_receipt
            ),
            Err(BleError::EscrowProofRejected),
            "fresh proof with zero witness for ctWrong MUST fail verification!"
        );
        // (iv) Freshly forged proof using `ctWrong`'s real encryption coins + victim's `cm_note_ring`!
        let k_wrong_b = encode_key_bit_planes(&k_wrong);
        let r_wrong = derive_note_blinders(&ctx, &rho);
        let mut forged_coins_proofs = Vec::with_capacity(CUCKOO_CHOICES);
        for choice_idx in 0..CUCKOO_CHOICES {
            let pc = &wrong_coins.paths[choice_idx];
            let mut s = Vec::with_capacity(shape.s_rings);
            s.extend_from_slice(&k_wrong_b);
            s.extend_from_slice(&r_wrong);
            for lvl in &pc.r_nodes {
                s.extend_from_slice(lvl);
            }
            s.extend_from_slice(&pc.r_enc);
            s.extend_from_slice(&pc.e_tag);
            s.extend_from_slice(&pc.e_int_eff);
            s.extend_from_slice(&pc.e_leaf_eff);
            s.extend_from_slice(&pc.e_enc_eff);
            let (e_d_lo, e_d_hi) = split_e_d_base256(&pc.e_d_eff);
            s.push(e_d_lo);
            s.push(e_d_hi);
            let mut tr = init_ble_escrow_path_transcript(
                &ctx,
                &wrong_ct_anchor,
                &reg1.root,
                b"alice@dregg.net",
                &wrong_body,
                &receipt.cm_note_ring,
                choice_idx,
            );
            let mut rng = XofRng::from_seed([0xAAu8; 32]);
            let (p, _) = dsig_lattice_pcs::lnp_lite::prove_lnp_lite_tampered(
                crs,
                shape,
                &mut tr,
                &s,
                |ch| {
                    build_ble_escrow_path_statement(
                        &ctx,
                        &reg1.root,
                        b"alice@dregg.net",
                        &receipt.cm_note_ring,
                        choice_idx,
                        &wrong_ct.paths[choice_idx],
                        ch,
                    )
                    .unwrap()
                },
                &mut rng,
                &forge_tamper,
            )
            .expect("freshly generate forged LNP-Lite proof with wrong key coins");
            forged_coins_proofs.push(p.to_bytes(shape));
        }
        let forged_coins_receipt = DaEscrowReceipt {
            ct_body_digest: wrong_body,
            cm_note_ring: receipt.cm_note_ring.clone(),
            path_lnp_proofs: forged_coins_proofs.try_into().unwrap(),
        };
        assert_eq!(
            DaIntermediatedBleEscrow::verify(
                &ctx,
                &reg1.root,
                b"alice@dregg.net",
                &wrong_ct_anchor,
                &wrong_ct_bytes,
                &forged_coins_receipt
            ),
            Err(BleError::EscrowProofRejected),
            "fresh proof with ctWrong's real coins against victim note_commit MUST fail!"
        );

        // 4. Reject mismatched `BleDirectoryRoot` (e.g., after another registration changes root),
        //    and the historical `witness_for_at_root` recovers Alice's pre-update ciphertext!
        let (_, pk_bob) = keygen_with_seed(&ctx, [0x34u8; 32]);
        let reg2 = curator.register(b"bob@dregg.net", &pk_bob).expect("register bob");
        assert_ne!(reg1.root, reg2.root);
        assert_eq!(
            DaIntermediatedBleEscrow::verify(&ctx, &reg2.root, b"alice@dregg.net", &anchor, &ct_bytes, &receipt),
            Err(BleError::RootMismatch)
        );
        // Alice recovers historical witness at `ct.root_digest` after Bob registered!
        let hist_wit = curator
            .witness_for_at_root(b"alice@dregg.net", &ct.root_digest)
            .expect("historical witness at send-time root");
        assert_eq!(decrypt_local(&ctx, &sk_alice, &hist_wit, &ct).unwrap(), k_note);

        // 5. Reject mismatched `note_commit` (`NoteCommitMismatch` now actively enforced!).
        let mut bad_anchor = anchor;
        bad_anchor.note_commit[0] ^= 0x01;
        assert_eq!(
            DaIntermediatedBleEscrow::verify(&ctx, &reg1.root, b"alice@dregg.net", &bad_anchor, &ct_bytes, &receipt),
            Err(BleError::NoteCommitMismatch)
        );

        // 6. Reject 1-bit flip in hiding `LNP-Lite` proof (on path 2 as well as path 0!).
        let mut bad_receipt = receipt.clone();
        bad_receipt.path_lnp_proofs[2][70] ^= 0x01;
        assert_eq!(
            DaIntermediatedBleEscrow::verify(&ctx, &reg1.root, b"alice@dregg.net", &anchor, &ct_bytes, &bad_receipt),
            Err(BleError::EscrowProofRejected)
        );

        // 7. Reject zeroed Nomad sentinel anchor, an empty directory / unregistered recipient!
        let zero_anchor = OnChainBleAnchor {
            note_commit: [0u8; 48],
            da_root: anchor.da_root,
        };
        assert_eq!(
            DaIntermediatedBleEscrow::verify(&ctx, &reg1.root, b"alice@dregg.net", &zero_anchor, &ct_bytes, &receipt),
            Err(BleError::ZeroAnchorRejected)
        );
        let empty_root = BleDirectoryRoot::zero(ctx.params().kappa);
        assert_eq!(
            DaIntermediatedBleEscrow::prove(&ctx, &empty_root, b"nobody", &k_note, &rho, [0x11; 32]),
            Err(BleError::UnregisteredRecipient)
        );
        assert_eq!(
            DaIntermediatedBleEscrow::verify_with_registration(
                &ctx,
                &reg1.root,
                b"bob@dregg.net",
                &wit_alice,
                &anchor,
                &ct_bytes,
                &receipt
            ),
            Err(BleError::UnregisteredRecipient)
        );
    }

    /// Eighteen users in a table of 27 slots, with evictions on the way: at every root each user then
    /// registered has a witness that authenticates to that root, and nobody else has one.
    #[test]
    fn witnesses_at_every_earlier_root_authenticate() {
        let ctx = CuckooBleContext::everyday80(3, [0x52; 32]).unwrap();
        let mut curator = CuckooBleCurator::new(ctx.clone());
        let ids: Vec<Vec<u8>> = (0..22u8).map(|i| vec![b'u', i]).collect();
        let mut roots = vec![curator.root()];
        for (i, id) in ids.iter().enumerate() {
            let (_, pk) = keygen_with_seed(&ctx, [i as u8 + 1; 32]);
            roots.push(curator.register(id, &pk).unwrap().root);
        }
        assert!(curator.total_evictions() > 0);
        for (n, root) in roots.iter().enumerate() {
            let digest = root.digest32();
            for (i, id) in ids.iter().enumerate() {
                match curator.witness_for_at_root(id, &digest) {
                    Ok(w) if i < n => assert_eq!(&verify_witness(&ctx, &w).unwrap(), root),
                    Err(BleError::NotRegistered) if i >= n => {}
                    other => panic!("user {i} at root {n}: {:?}", other.map(|_| ())),
                }
            }
        }
        for id in &ids {
            assert_eq!(curator.witness_for(id).unwrap(), curator.witness_for_at_root(id, &roots[ids.len()].digest32()).unwrap());
        }
    }

    #[test]
    fn cuckoo_table_full_is_transactional_and_witness_path_is_authenticated() {
        // Transactional TableFull rollback at depth = 1 (`3^1 = 3` slots total!).
        let ctx = CuckooBleContext::everyday80(1, [0x51u8; 32]).expect("L=1 Everyday80 context");
        let mut curator = CuckooBleCurator::new(ctx.clone());
        let (_, pk0) = keygen_with_seed(&ctx, [0x01; 32]);
        let (_, pk1) = keygen_with_seed(&ctx, [0x02; 32]);
        let (_, pk2) = keygen_with_seed(&ctx, [0x03; 32]);
        let (_, pk3) = keygen_with_seed(&ctx, [0x04; 32]);

        let (sk0, _) = keygen_with_seed(&ctx, [0x01; 32]);
        curator.register(b"u0", &pk0).unwrap();
        curator.register(b"u1", &pk1).unwrap();
        let reg2 = curator.register(b"u2", &pk2).unwrap();
        assert_eq!(curator.len(), 3);
        let root_before = curator.root();
        let evictions_before = curator.total_evictions();
        let wit0_before = curator.witness_for(b"u0").unwrap();

        // Registering a 4th user into a full 3-slot table MUST return `TableFull` and leave
        // EVERY leaf, reverse mapping, root, and counter byte-for-byte identical!
        assert!(matches!(
            curator.register(b"u3", &pk3),
            Err(BleError::TableFull { .. })
        ));
        assert_eq!(curator.len(), 3);
        assert_eq!(curator.root(), root_before);
        assert_eq!(curator.total_evictions(), evictions_before);
        assert_eq!(curator.witness_for(b"u0").unwrap(), wit0_before);
        assert!(curator.witness_for(b"u3").is_err());
        // Retry MUST still return `TableFull`, NEVER `AlreadyRegistered`!
        assert!(matches!(
            curator.register(b"u3", &pk3),
            Err(BleError::TableFull { .. })
        ));

        // 384-bit identity tag digest (48 B) and 12 populated u32 coefficients.
        assert_eq!(id_tag_digest(b"u0").len(), 48);
        let tag0 = id_to_tag_ring(b"u0");
        assert_eq!(tag0.0[0].value() & 1, 1);
        assert!(tag0.0[8..12].iter().any(|c| c.value() != 0));

        // `decrypt_local` authenticates witness slot, trits, siblings, and leaf PK BEFORE decrypting!
        let msg = *b"authenticated-witness-test-32byt";
        let ct = encrypt_airgapped(&ctx, &reg2.root, b"u0", &msg, [0x77; 32]).unwrap();
        assert_eq!(decrypt_local(&ctx, &sk0, &wit0_before, &ct).unwrap(), msg);

        let mut bad_slot_wit = wit0_before.clone();
        bad_slot_wit.slot = (bad_slot_wit.slot + 1) % 3;
        assert_eq!(decrypt_local(&ctx, &sk0, &bad_slot_wit, &ct), Err(BleError::InvalidWitness));

        let mut bad_trit_wit = wit0_before.clone();
        bad_trit_wit.path_trits[0] = (bad_trit_wit.path_trits[0] + 1) % 3;
        assert_eq!(decrypt_local(&ctx, &sk0, &bad_trit_wit, &ct), Err(BleError::InvalidWitness));

        let mut bad_sib_wit = wit0_before.clone();
        bad_sib_wit.level_siblings[0][0][0].0[0] += Fp::new(1u64 << 40);
        assert_eq!(decrypt_local(&ctx, &sk0, &bad_sib_wit, &ct), Err(BleError::InvalidWitness));

        let mut bad_leaf_wit = wit0_before;
        bad_leaf_wit.leaf_pk.pk[0].0[0] += Fp::ONE;
        assert_eq!(decrypt_local(&ctx, &sk0, &bad_leaf_wit, &ct), Err(BleError::InvalidWitness));
    }
}
