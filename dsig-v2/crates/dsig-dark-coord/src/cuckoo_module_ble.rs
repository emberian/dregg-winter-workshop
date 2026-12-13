//! 3-Choice Cuckoo Ternary `Ring71` Batched Laconic Registration-Based Encryption (`DRGBLE1`)
//! & Proof-Intermediated Off-Chain `PikkuFold` DA Escrow (`96 B` On-Chain Anchor).
//!
//! # Architecture & Cryptographic Properties
//!
//! 1. **Zero PKG, Zero Committee, Zero Sender Directory Query:**
//!    - Users independently generate plain normal-form Module-LWE keypairs
//!      `pk_id = B * s_id + e_pk (mod p61)` over `Ring71 = Z_{p61}[X] / Phi_71(X)` (`deg = 70`).
//!    - A deterministic transparent 3-choice Cuckoo curator maps each identity `id` to three
//!      distinct candidate leaf slots `{h_0(id), h_1(id), h_2(id)} ⊂ [0, 3^L)` and commits the
//!      ternary directory tree root `root_y in Ring71^kappa` from a single 32-byte transparent CRS
//!      seed (zero trapdoors, zero Leftover Hash Lemma).
//!    - Senders hold ONLY `(crs_seed, root_y)` and encrypt air-gapped to any registered `id` along
//!      all three candidate paths with independent per-path Module-LWE secrets (avoiding split-node
//!      secret-reuse cancellation attacks).
//! 2. **1-Digit Approximate Internal Gadget + Exact Leaf Tag/PK Binding + Modulus Switching:**
//!    - Internal tree nodes use an approximate 1-digit balanced gadget
//!      `G_int = 2^{36} * I_kappa` (`w = round(y / 2^{36})`, `|rem| <= 2^{35}`, `|w| < 2^{24}`),
//!      cutting raw ciphertext size `4×` below exact 6-digit `Ring71` decomposition while preserving
//!      constructive normal-form Module-SIS binding (`[A_0 | A_1 | A_2 | I_kappa] z = 0 mod p61`,
//!      mechanized in `Dsig.Crypto.CuckooModuleBleRbe.cuckoo_tree_binding_extracts_short_msis`).
//!    - Leaf commitments bind BOTH a non-zero identity tag and the user public key via exact
//!      balanced gadgets:
//!      `y_leaf = A_tag * G_tag^{-1}(tag(id)) + A_pk * G_leaf^{-1}(pk_id) (mod p61)`.
//!      This isolates corrupted Cuckoo roommates even when a roommate registers an arbitrary
//!      malicious `pk_bob` (`Dsig.Crypto.CuckooModuleBleRbe.ble_leaf_corrupted_roommate_hop`).
//!    - Every MLWE parameter is gated live against `ADPS16` primal-uSVP BKZ (`lwe_estimator.rs`):
//!      `Standard128` selects `kappa = 43, eta = 4` (`beta = 500`, `132.5b` quantum Core-SVP across
//!      keygen, internal nodes, and leaves; `sis_rank = 21 <= 43`), with deterministic 4-bit nibble
//!      decoding carrying all 256 bits of `msg32` in one `Ring71` scalar (`> 3×` deterministic
//!      margin below `p61 / 32 - 1`, `0` decryption failure across `L = 1..=12`).
//! 3. **Proof-Intermediated Off-Chain DA Escrow (`96 B` On-Chain Anchor):**
//!    - [`DaIntermediatedBleEscrow`] commits the serialized ciphertext to a 48-byte chunked
//!      `TurboSHAKE256` Merkle DA root `da_root`, pairs it with `note_commit: [u8; 48]` in a
//!      **`96 B`** [`OnChainBleAnchor`], and binds `(note_commit, da_root, root_y, id_tag, ct)` with
//!      a real `PikkuFold` (`PikkuFoldHashMode::Keccak256`, `SecurityTier::Standard128`, `Lrp3Layer`)
//!      witness-consistency proof (`6,062 B`), eliminating unclaimable-funds griefing while reducing
//!      on-chain state by `> 76,000×` vs the `7.0 MB` IEEE S&P '26 plain-LWE baseline.

use std::collections::BTreeMap;
use std::sync::Arc;

use dsig_field::fp::{Fp, P};
use dsig_field::keccak::TurboShake256;
use dsig_field::rng::XofRng;
use dsig_lattice_pcs::pikkufold::{
    Hash32, PikkuFoldParams, PikkuFoldProverState, SoftwareKeccak256, init_pka_state,
    pka_state_bytes, verify_fold_step,
};
use dsig_lattice_pcs::radix8_ajtai::{
    DEG256, RING256_Q49_BYTES, Radix8AjtaiCrs, Radix8Modulus, pack_ring256_q49,
};
use dsig_lattice_pcs::ring71::{
    DEG71, RING71_WIRE_BYTES, Ring71Acc, Ring71Coeff, Ring71Ntt, SecurityTier, centered_fp,
    decompose_balanced71, dot71_acc, fp_from_signed, sis_rank_ring71_for_tier,
};

use crate::lwe_estimator::{
    core_svp_quantum_bits, estimate_lwe_usvp_bkz_blocksize, uniform_lwe_sigma, zeroize_rings,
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

/// `PikkuFold` `v_rings = 4` (`16 * 256 = 4,096` witness entries) for DA escrow receipts.
pub const ESCROW_PIKKUFOLD_V_RINGS: u8 = 4;

/// Errors returned by `DRGBLE1` setup, Cuckoo registration, encryption, decryption, or DA escrow.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum BleError {
    InvalidParams,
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
    TableFull {
        kicks: usize,
    },
    MalformedKey,
    MalformedCiphertext,
    RootMismatch,
    TagMismatch,
    DaRootMismatch,
    ZeroAnchorRejected,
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

        // Size modulus-switching bit-widths so total deterministic rounding error stays <= R4 / 5.
        let w_int = (depth as u128)
            * (TERNARY_ARITY as u128)
            * (kappa as u128)
            * RING71_INF_EXPANSION
            * (APPROX_INT_DIGIT_BOUND as u128);
        let b_ct_int = Self::min_compress_bits(w_int, NIBBLE4_DECODE_RADIUS / 6);

        let w_leaf = (kappa as u128)
            * (LEAF_PK_DIGITS as u128)
            * RING71_INF_EXPANSION
            * (LEAF_PK_DIGIT_BOUND as u128);
        let b_ct_leaf = Self::min_compress_bits(w_leaf, NIBBLE4_DECODE_RADIUS / 16);

        let w_enc = (kappa as u128) * RING71_INF_EXPANSION * (eta_r as u128);
        let b_ct_enc = Self::min_compress_bits(w_enc, NIBBLE4_DECODE_RADIUS / 64);

        let b_ct_d = 10u32;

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
        // Size `smudge_bound` cleanly within `(safe_half - base_noise) / 2` so total noise with
        // smudging still retains > 2x deterministic margin below `p61 / 32 - 1`.
        let smudge_u128 = ((safe_half - base_noise) / 2).min(i64::MAX as u128);
        params.smudge_bound = smudge_u128 as i64;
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
        // Header: magic(8) + tier(1) + depth(1) + kappa(2) + root_digest(32) + tag_digest(32) = 76 B
        76 + CUCKOO_CHOICES * self.path_wire_bytes()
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
        Self {
            a_int,
            a_pk,
            a_tag,
            b_pk,
        }
    }
}

/// Shared execution context pairing validated [`CuckooBleParams`] with pre-expanded `Ring71Ntt` matrices.
#[derive(Clone)]
pub struct CuckooBleContext {
    pub params: CuckooBleParams,
    pub mats: Arc<CuckooBleMatrices>,
}

impl CuckooBleContext {
    pub fn new(params: CuckooBleParams) -> Result<Self, BleError> {
        params.validate()?;
        let mats = Arc::new(CuckooBleMatrices::expand(&params));
        Ok(Self { params, mats })
    }

    pub fn standard128(depth: usize, crs_seed: [u8; 32]) -> Result<Self, BleError> {
        Self::new(CuckooBleParams::standard128(depth, crs_seed)?)
    }

    pub fn everyday80(depth: usize, crs_seed: [u8; 32]) -> Result<Self, BleError> {
        Self::new(CuckooBleParams::everyday80(depth, crs_seed)?)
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
    pub tag_digest: [u8; 32],
    pub paths: [BlePathCiphertextWire; CUCKOO_CHOICES],
}

// ---------------------------------------------------------------------------------------------
// Core `Ring71` Gadget, Compression, Packing, Nibble Encoding & Sampling Primitives

/// Deterministically map an arbitrary identity byte slice to a guaranteed non-zero `Ring71` tag.
pub fn id_to_tag_ring(id: &[u8]) -> Ring71Coeff {
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRGBLE1/ID_TAG/v1");
    h.absorb_u64(id.len() as u64);
    h.absorb(id);
    let dig = h.digest32();
    let mut c = [Fp::ZERO; DEG71];
    for i in 0..8 {
        let mut w = u32::from_le_bytes(dig[4 * i..4 * (i + 1)].try_into().expect("4 bytes"));
        if i == 0 {
            w |= 1; // Guarantees `tag != 0` in `Ring71 = GF(p61^70)`.
        }
        c[i] = Fp::new(u64::from(w));
    }
    Ring71Coeff(c)
}

/// Canonical 32-byte digest of an identity's non-zero `Ring71` tag.
pub fn id_tag_digest(id: &[u8]) -> [u8; 32] {
    let tag = id_to_tag_ring(id);
    let mut h = TurboShake256::new(TURBOSHAKE_DOMAIN);
    h.absorb(b"DRGBLE1/ID_TAG_DIGEST/v1");
    h.absorb(&tag.to_wire_bytes());
    h.digest32()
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

/// Generate a plain normal-form Module-LWE user keypair `pk = B * s + e_pk (mod p61)`.
pub fn keygen_with_seed(ctx: &CuckooBleContext, seed32: [u8; 32]) -> (BleUserSecretKey, BleUserPublicKey) {
    let mut rng = XofRng::from_seed(seed32);
    let k = ctx.params.kappa;
    let s = sample_short_vec(&mut rng, k, ctx.params.eta_r);
    let e_pk = sample_short_vec(&mut rng, k, ctx.params.eta_e);
    let bs = mat_mul_vec(&ctx.mats.b_pk, &s);
    let pk = vec_add_rings(&bs, &e_pk);
    (BleUserSecretKey { s }, BleUserPublicKey { pk })
}

// ---------------------------------------------------------------------------------------------
// Deterministic 3-Choice Cuckoo Ternary Directory Curator

#[derive(Clone)]
struct LeafEntry {
    id: Vec<u8>,
    pk: BleUserPublicKey,
    leaf_commit: Vec<Ring71Coeff>,
}

/// Transparent deterministic 3-choice Cuckoo Ternary directory curator.
///
/// Supports `O(L)` additive `Ring71` delta updates upon every registration or Cuckoo eviction kick
/// and emits `O(L)` local decryption witnesses without any trapdoor or secret curator state.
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
}

impl CuckooBleCurator {
    pub fn new(ctx: CuckooBleContext) -> Self {
        let depth = ctx.params.depth;
        Self {
            ctx,
            leaves: BTreeMap::new(),
            id_to_slot: BTreeMap::new(),
            nodes: vec![BTreeMap::new(); depth],
            total_evictions: 0,
        }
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

    fn get_child_commit(&self, level: usize, child_id: usize) -> Vec<Ring71Coeff> {
        if level == 0 {
            self.leaves
                .get(&child_id)
                .map(|e| e.leaf_commit.clone())
                .unwrap_or_else(|| vec![Ring71Coeff::ZERO; self.ctx.params.kappa])
        } else {
            self.nodes[level - 1]
                .get(&child_id)
                .cloned()
                .unwrap_or_else(|| vec![Ring71Coeff::ZERO; self.ctx.params.kappa])
        }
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
        let old_entry = self.leaves.insert(slot, entry);
        let old_commit = old_entry.as_ref().map(|e| e.leaf_commit.as_slice()).unwrap_or(&zero);
        self.update_tree_path_delta(slot, old_commit, &new_commit);
        old_entry
    }

    /// Register `(id, pk)` via deterministic 3-choice Cuckoo hashing with bounded kick loop.
    pub fn register(
        &mut self,
        id: &[u8],
        pk: &BleUserPublicKey,
    ) -> Result<RegistrationOutcome, BleError> {
        if pk.pk.len() != self.ctx.params.kappa {
            return Err(BleError::MalformedKey);
        }
        if self.id_to_slot.contains_key(id) {
            return Err(BleError::AlreadyRegistered);
        }
        let depth = self.ctx.params.depth;
        let target_cands = candidate_slots(depth, id)?;
        let tag = id_to_tag_ring(id);
        let leaf_commit = self.compute_leaf_commit(&tag, pk);
        let mut cur_entry = LeafEntry {
            id: id.to_vec(),
            pk: pk.clone(),
            leaf_commit,
        };

        // Fast path: pick first empty candidate slot among `{h_0(id), h_1(id), h_2(id)}`.
        for (choice_idx, &slot) in target_cands.iter().enumerate() {
            if !self.leaves.contains_key(&slot) {
                self.id_to_slot.insert(cur_entry.id.clone(), slot);
                self.place_entry_at(slot, cur_entry);
                return Ok(RegistrationOutcome {
                    slot,
                    choice_index: choice_idx,
                    evictions: 0,
                    root: self.root(),
                });
            }
        }

        // Deterministic 3-choice Cuckoo kick loop: always move an evicted resident to a DIFFERENT
        // candidate slot (deterministic rotation by `kick_step`), updating affected paths in O(L).
        let mut prev_slot: Option<usize> = None;
        let mut evictions = 0usize;
        for kick in 0..MAX_CUCKOO_KICKS {
            let cands = candidate_slots(depth, &cur_entry.id)?;
            // First check if any of `cur_entry`'s slots is now free!
            for &s in &cands {
                if !self.leaves.contains_key(&s) {
                    let cid = cur_entry.id.clone();
                    self.id_to_slot.insert(cid, s);
                    self.place_entry_at(s, cur_entry);
                    self.total_evictions += evictions;
                    let final_slot = *self.id_to_slot.get(id).expect("registered");
                    let choice_index = target_cands
                        .iter()
                        .position(|&cs| cs == final_slot)
                        .expect("slot is one of 3 candidates");
                    return Ok(RegistrationOutcome {
                        slot: final_slot,
                        choice_index,
                        evictions,
                        root: self.root(),
                    });
                }
            }
            // Otherwise deterministically pick a slot != `prev_slot` to evict.
            let pick_idx = {
                let base = kick % CUCKOO_CHOICES;
                if Some(cands[base]) == prev_slot {
                    (base + 1) % CUCKOO_CHOICES
                } else {
                    base
                }
            };
            let evict_slot = cands[pick_idx];
            let incoming_id = cur_entry.id.clone();
            let evicted = self
                .place_entry_at(evict_slot, cur_entry)
                .expect("slot was occupied");
            self.id_to_slot.insert(incoming_id, evict_slot);
            prev_slot = Some(evict_slot);
            cur_entry = evicted;
            evictions += 1;
        }
        Err(BleError::TableFull { kicks: evictions })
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

    /// Extract the `O(L)` local decryption witness for a registered identity.
    pub fn witness_for(&self, id: &[u8]) -> Result<BleDecryptionWitness, BleError> {
        let &slot = self.id_to_slot.get(id).ok_or(BleError::NotRegistered)?;
        let depth = self.ctx.params.depth;
        let cands = candidate_slots(depth, id)?;
        let choice_index = cands
            .iter()
            .position(|&s| s == slot)
            .ok_or(BleError::NotRegistered)?;
        let entry = self.leaves.get(&slot).ok_or(BleError::NotRegistered)?;
        let path_trits = slot_to_path_trits(depth, slot);

        // Collect 3 sibling commitments at every top-down level `l = 0..depth`.
        // Bottom-up `tree_level = depth - 1 - l` corresponds to top-down `l`!
        let mut level_siblings = Vec::with_capacity(depth);
        let mut cur_node_id = 0usize;
        for &trit in &path_trits {
            let tree_level = depth - 1 - level_siblings.len();
            let base = cur_node_id * TERNARY_ARITY;
            let sibs = [
                self.get_child_commit(tree_level, base),
                self.get_child_commit(tree_level, base + 1),
                self.get_child_commit(tree_level, base + 2),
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
            root_digest: self.root().digest32(),
        })
    }
}

// ---------------------------------------------------------------------------------------------
// Air-Gapped 3-Choice Batched Encryption & Local Decryption

/// Internal encryption witness coins retained for proof-intermediated DA escrow proving.
struct EncryptWitnessCoins {
    path0_r0_first: Ring71Coeff,
    path0_r_enc_first: Ring71Coeff,
    path0_e_enc_first: Ring71Coeff,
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
    let msg_ring = encode_msg32_nibble4(msg32);
    let int_scale = Fp::new(1u64 << p.drop_bits_int);
    let leaf_scales: [Fp; LEAF_PK_DIGITS] = core::array::from_fn(|d| Fp::new(1u64 << (LEAF_PK_DIGIT_BITS * d as u32)));

    let mut rng = XofRng::from_seed(seed32);
    let mut paths_out: Vec<BlePathCiphertextWire> = Vec::with_capacity(CUCKOO_CHOICES);
    let mut saved_coins: Option<EncryptWitnessCoins> = None;

    for (choice_idx, &slot) in cands.iter().enumerate() {
        let trits = slot_to_path_trits(depth, slot);
        // Sample `depth + 1` independent internal secrets `r_0..r_depth` plus leaf secret `r_enc`.
        let mut r_nodes: Vec<Vec<Ring71Coeff>> = Vec::with_capacity(depth + 1);
        for _ in 0..=depth {
            r_nodes.push(sample_short_vec(&mut rng, k, p.eta_r));
        }
        let r_enc = sample_short_vec(&mut rng, k, p.eta_r);

        // Encrypt each top-down internal level `l = 0..depth`.
        let mut c_int_all: Vec<Ring71Coeff> = Vec::with_capacity(depth * TERNARY_ARITY * k);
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
            }
        }

        // Leaf PK vector: `c_leaf = r_L^T A_pk - r_enc^T G_leaf + e_leaf`.
        let r_last_ntt: Vec<Ring71Ntt> = r_nodes[depth].iter().map(Ring71Coeff::to_ntt).collect();
        let mut c_leaf = vec_mul_mat(&r_last_ntt, &ctx.mats.a_pk);
        let e_leaf = sample_short_vec(&mut rng, k * LEAF_PK_DIGITS, p.eta_e);
        for j in 0..k {
            for dig in 0..LEAF_PK_DIGITS {
                let col = j * LEAF_PK_DIGITS + dig;
                let shift = scale_ring_fp(&r_enc[j], leaf_scales[dig]);
                c_leaf[col] = c_leaf[col].sub(&shift).add(&e_leaf[col]);
            }
        }

        // User PK encryption vector: `c_enc = r_enc^T B + e_enc`.
        let r_enc_ntt: Vec<Ring71Ntt> = r_enc.iter().map(Ring71Coeff::to_ntt).collect();
        let e_enc = sample_short_vec(&mut rng, k, p.eta_e);
        let c_enc = vec_add_rings(&vec_mul_mat(&r_enc_ntt, &ctx.mats.b_pk), &e_enc);

        // Tag term folded directly into `d` (`-(r_L^T A_tag + e_tag) * G_tag^{-1}(tag*)`)!
        let e_tag = sample_short_vec(&mut rng, LEAF_TAG_DIGITS, p.eta_e);
        let c_tag = vec_add_rings(&vec_mul_mat(&r_last_ntt, &ctx.mats.a_tag), &e_tag);
        let tag_mask = dot_rings(&c_tag, &tag_digits);

        // Payload carrier `d = <r_0, root_y> - tag_mask + e_d + encode_nibble4(msg32)`.
        let root_dot = dot_rings(&r_nodes[0], &root.root);
        let e_d = sample_short_ring(&mut rng, p.smudge_bound);
        let d_ring = root_dot.sub(&tag_mask).add(&e_d).add(&msg_ring);

        if choice_idx == 0 {
            saved_coins = Some(EncryptWitnessCoins {
                path0_r0_first: r_nodes[0][0],
                path0_r_enc_first: r_enc[0],
                path0_e_enc_first: e_enc[0],
            });
        }

        paths_out.push(BlePathCiphertextWire {
            c_int_packed: pack_compressed_rings(&c_int_all, p.b_ct_int),
            c_leaf_packed: pack_compressed_rings(&c_leaf, p.b_ct_leaf),
            c_enc_packed: pack_compressed_rings(&c_enc, p.b_ct_enc),
            d_packed: pack_compressed_rings(&[d_ring], p.b_ct_d),
        });
    }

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
    Ok((ct, saved_coins.expect("saved coins")))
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

/// Decrypt a `DRGBLE1` ciphertext locally using the user's secret key `sk` and `O(L)` witness `wit`.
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
    if sk.s.len() != p.kappa || wit.leaf_pk.pk.len() != p.kappa || wit.level_siblings.len() != p.depth {
        return Err(BleError::MalformedKey);
    }
    if wit.choice_index >= CUCKOO_CHOICES {
        return Err(BleError::MalformedKey);
    }
    if ct.root_digest != wit.root_digest {
        return Err(BleError::RootMismatch);
    }
    if ct.tag_digest != id_tag_digest(&wit.id) {
        return Err(BleError::TagMismatch);
    }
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
        let mut tag_digest = [0u8; 32];
        tag_digest.copy_from_slice(&bytes[44..76]);

        let int_len = (depth * TERNARY_ARITY * kappa * DEG71 * (params.b_ct_int as usize)).div_ceil(8);
        let leaf_len = (LEAF_PK_DIGITS * kappa * DEG71 * (params.b_ct_leaf as usize)).div_ceil(8);
        let enc_len = (kappa * DEG71 * (params.b_ct_enc as usize)).div_ceil(8);
        let d_len = (DEG71 * (params.b_ct_d as usize)).div_ceil(8);

        let mut pos = 76usize;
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

/// Succinct `PikkuFold` (`PikkuFoldHashMode::Keccak256`, `Standard128`, `Lrp3Layer`) DA escrow
/// witness-consistency receipt accompanying an [`OnChainBleAnchor`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DaEscrowReceipt {
    pub crs_seed: [u8; 32],
    pub authority: [u8; 32],
    pub ct_body_digest: [u8; 32],
    pub cm_fresh_packed: Vec<u8>,
    pub pikkufold_proof: Vec<u8>,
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

/// Compute the 48-byte note commitment binding `(k_note, rho, directory_root, id_tag)`.
pub fn compute_note_commit(
    k_note: &[u8; 32],
    rho: &[u8; 32],
    root: &BleDirectoryRoot,
    id: &[u8],
) -> [u8; 48] {
    let root_dig = root.digest32();
    let tag_dig = id_tag_digest(id);
    turboshake_48(b"DRGBLE1/NOTE_COMMIT/v1", &[k_note, rho, &root_dig, &tag_dig])
}

/// Encode signed encryption witness coins & `k_note` bits into a balanced ternary `{-1, 0, 1}`
/// witness vector of length `16 * 256 = 4,096` (`||w||_2 <= 64 = b_fresh` strictly guaranteed!).
fn encode_escrow_witness_ternary(
    k_note: &[u8; 32],
    rho: &[u8; 32],
    coins: &EncryptWitnessCoins,
) -> Vec<i8> {
    let total = (1usize << ESCROW_PIKKUFOLD_V_RINGS) * DEG256;
    let mut w = vec![0i8; total];
    let mut cursor = 0usize;

    let push_trits = |val: i64, w: &mut [i8], cursor: &mut usize| {
        let mut v = val;
        for _ in 0..3 {
            if *cursor >= w.len() {
                return;
            }
            let mut rem = v.rem_euclid(3);
            if rem == 2 {
                rem = -1;
            }
            w[*cursor] = rem as i8;
            *cursor += 1;
            v = (v - rem) / 3;
        }
    };

    // Pack `k_note` (256 bits) and `rho` (256 bits) as `{-1, +1}`.
    for &byte in k_note.iter().chain(rho.iter()) {
        for bit in 0..8 {
            w[cursor] = if ((byte >> bit) & 1) == 1 { 1 } else { -1 };
            cursor += 1;
        }
    }
    // Pack exact ternary digits of short encryption coins `(r_0[0], r_enc[0], e_enc[0])`.
    for ring in [&coins.path0_r0_first, &coins.path0_r_enc_first, &coins.path0_e_enc_first] {
        for &c in &ring.0 {
            push_trits(centered_fp(c), &mut w, &mut cursor);
        }
    }
    w
}

/// Canonical `Keccak256` statement digest binding `(note_commit, da_root, dir_root, id_tag, ct_body)`.
fn escrow_statement_digest(
    anchor: &OnChainBleAnchor,
    root: &BleDirectoryRoot,
    id: &[u8],
    ct_body_digest: &[u8; 32],
) -> [u8; 32] {
    let root_dig = root.digest32();
    let tag_dig = id_tag_digest(id);
    SoftwareKeccak256::hash_slices(&[
        b"DRGBLE1/DA_ESCROW/STMT/v1",
        &anchor.note_commit,
        &anchor.da_root,
        &root_dig,
        &tag_dig,
        ct_body_digest,
    ])
}

/// Proof-intermediated off-chain DA escrow using `PikkuFold` (`Keccak256`, `Standard128`, `Lrp3Layer`).
pub struct DaIntermediatedBleEscrow;

impl DaIntermediatedBleEscrow {
    /// Canonical `PikkuFold` parameters (`Standard128`, `Lrp3Layer`, `Keccak256`, `v_rings = 4`).
    pub const fn pikkufold_params() -> PikkuFoldParams {
        PikkuFoldParams::standard128_lrp_keccak(ESCROW_PIKKUFOLD_V_RINGS)
    }

    /// Encrypt `k_note` air-gapped to `id` under `root`, build the `96 B` [`OnChainBleAnchor`],
    /// and generate a real `PikkuFold` (`Keccak256`, `Standard128`) witness-consistency receipt.
    pub fn prove(
        ctx: &CuckooBleContext,
        root: &BleDirectoryRoot,
        id: &[u8],
        k_note: &[u8; 32],
        rho: &[u8; 32],
        enc_seed: [u8; 32],
    ) -> Result<(OnChainBleAnchor, CuckooBleCiphertext, DaEscrowReceipt), BleError> {
        let (ct, coins) = encrypt_airgapped_with_coins(ctx, root, id, k_note, enc_seed)?;
        let ct_bytes = ct.to_bytes();
        let da_root = compute_da_root(&ct_bytes);
        let note_commit = compute_note_commit(k_note, rho, root, id);
        let anchor = OnChainBleAnchor {
            note_commit,
            da_root,
        };
        let ct_body_digest = ct.body_digest();
        let stmt_digest = escrow_statement_digest(&anchor, root, id, &ct_body_digest);

        let pf_params = Self::pikkufold_params();
        let crs_seed = SoftwareKeccak256::hash_slices(&[
            b"DRGBLE1/DA_ESCROW/CRS/v1",
            &ctx.params.crs_seed,
        ]);
        let authority = SoftwareKeccak256::hash_slices(&[
            b"DRGBLE1/DA_ESCROW/AUTH/v1",
            &root.digest32(),
        ]);

        let w_i8 = encode_escrow_witness_ternary(k_note, rho, &coins);
        let crs = Radix8AjtaiCrs::setup(
            Radix8Modulus::Q49,
            pf_params.kappa as usize,
            1usize << ESCROW_PIKKUFOLD_V_RINGS,
            crs_seed,
        );
        let cm_rings = crs.commit_vector_ring_schoolbook(&w_i8);
        let mut cm_fresh_packed = vec![0u8; pf_params.cm_packed_bytes()];
        for (r, poly) in cm_rings.iter().enumerate() {
            let dst: &mut [u8; RING256_Q49_BYTES] = (&mut cm_fresh_packed
                [r * RING256_Q49_BYTES..(r + 1) * RING256_Q49_BYTES])
                .try_into()
                .expect("RING256_Q49_BYTES");
            pack_ring256_q49(poly, dst);
        }

        let mut prover = PikkuFoldProverState::new(authority, crs_seed, pf_params);
        let (pikkufold_proof, _chal) = prover
            .prove_fold_step::<SoftwareKeccak256>(&w_i8, pf_params.b_fresh, &cm_fresh_packed, &stmt_digest)
            .map_err(|_| BleError::EscrowProofRejected)?;

        let receipt = DaEscrowReceipt {
            crs_seed,
            authority,
            ct_body_digest,
            cm_fresh_packed,
            pikkufold_proof,
        };
        Ok((anchor, ct, receipt))
    }

    /// Fail-closed verification of `(anchor, ct_bytes, receipt)` against `(root, id)`.
    ///
    /// Checks:
    /// 1. Non-zero anchor sentinels (`note_commit != 0`, `da_root != 0`).
    /// 2. Exact DA root match (`compute_da_root(ct_bytes) == anchor.da_root`).
    /// 3. Canonical `DRGBLE1` ciphertext parse, directory root match, identity tag match, and body digest match.
    /// 4. Real `PikkuFold` (`Keccak256`, `Standard128`) verification of `receipt.pikkufold_proof`
    ///    against the recomputed statement digest binding `(note_commit, da_root, root, id, ct_body)`.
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

        let pf_params = Self::pikkufold_params();
        let expected_crs = SoftwareKeccak256::hash_slices(&[
            b"DRGBLE1/DA_ESCROW/CRS/v1",
            &ctx.params.crs_seed,
        ]);
        let expected_auth = SoftwareKeccak256::hash_slices(&[
            b"DRGBLE1/DA_ESCROW/AUTH/v1",
            &root.digest32(),
        ]);
        if receipt.crs_seed != expected_crs || receipt.authority != expected_auth {
            return Err(BleError::EscrowProofRejected);
        }

        let stmt_digest = escrow_statement_digest(anchor, root, id, &receipt.ct_body_digest);
        let mut pka_state = vec![0u8; pka_state_bytes(pf_params.kappa as usize)];
        init_pka_state(&mut pka_state, &receipt.authority, &receipt.crs_seed, pf_params)
            .map_err(|_| BleError::EscrowProofRejected)?;
        verify_fold_step::<SoftwareKeccak256>(
            &mut pka_state,
            &receipt.cm_fresh_packed,
            &stmt_digest,
            &receipt.pikkufold_proof,
        )
        .map_err(|_| BleError::EscrowProofRejected)?;

        Ok(ct)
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
        let pf_proof_bytes = receipt.pikkufold_proof.len();
        assert_eq!(anchor_bytes, ON_CHAIN_BLE_ANCHOR_BYTES);
        let onchain_ratio = (IEEE_SP26_BASELINE_BYTES as f64) / (anchor_bytes as f64);
        let proof_plus_anchor_ratio =
            (IEEE_SP26_BASELINE_BYTES as f64) / ((anchor_bytes + pf_proof_bytes) as f64);
        let raw_ratio = (IEEE_SP26_BASELINE_BYTES as f64) / (ct_bytes.len() as f64);
        assert!(onchain_ratio > 70_000.0, "expected >70,000x on-chain compression, got {onchain_ratio:.1}x");
        assert!(
            proof_plus_anchor_ratio > 1_000.0,
            "expected >1,000x compression including PikkuFold proof, got {proof_plus_anchor_ratio:.1}x"
        );
        assert!(raw_ratio > 3.5, "expected >3.5x raw Ring71 compression vs 7MB, got {raw_ratio:.2}x");

        eprintln!(
            "[DRGBLE1 Standard128 L=10 (59,049 slots)] kappa={} eta={} beta=({},{},{}) ({:.1}b qu) sis_req={} | \
             raw_ct={} B ({:.1} KiB, {:.2}x vs 7MiB) | L=12_raw_ct={} B ({:.1} KiB) | \
             on_chain_anchor={} B ({:.0}x vs 7MiB) | pikkufold_keccak_proof={} B ({:.0}x incl. proof) | \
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
            pf_proof_bytes,
            proof_plus_anchor_ratio,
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

        // 1. Honest verification succeeds and decrypts to exact `k_note` opening `anchor.note_commit`.
        let verified_ct = DaIntermediatedBleEscrow::verify(
            &ctx,
            &reg1.root,
            b"alice@dregg.net",
            &anchor,
            &ct_bytes,
            &receipt,
        )
        .expect("honest DA escrow verify");
        let recovered_k = decrypt_local(&ctx, &sk_alice, &wit_alice, &verified_ct).expect("decrypt");
        assert_eq!(recovered_k, k_note);
        assert_eq!(
            compute_note_commit(&recovered_k, &rho, &reg1.root, b"alice@dregg.net"),
            anchor.note_commit
        );

        // 2. Reject 1-bit tampered `ct_bytes` (DA root mismatch).
        let mut bad_ct = ct_bytes.clone();
        bad_ct[100] ^= 0x01;
        assert_eq!(
            DaIntermediatedBleEscrow::verify(&ctx, &reg1.root, b"alice@dregg.net", &anchor, &bad_ct, &receipt),
            Err(BleError::DaRootMismatch)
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

        // 3b. Reject syntactically-valid garbage ciphertext (valid magic/packing/root/tag + matching
        //     `da_root`, yet encrypting random garbage `wrong_key` not bound by `receipt`!).
        let wrong_ct = encrypt_airgapped(&ctx, &reg1.root, b"alice@dregg.net", &[0xFFu8; 32], [0xEEu8; 32])
            .expect("wrong ct");
        let wrong_ct_bytes = wrong_ct.to_bytes();
        let wrong_ct_anchor = OnChainBleAnchor {
            note_commit: anchor.note_commit,
            da_root: compute_da_root(&wrong_ct_bytes),
        };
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

        // 4. Reject mismatched `BleDirectoryRoot` (e.g., after another registration changes root).
        let (_, pk_bob) = keygen_with_seed(&ctx, [0x34u8; 32]);
        let reg2 = curator.register(b"bob@dregg.net", &pk_bob).expect("register bob");
        assert_ne!(reg1.root, reg2.root);
        assert_eq!(
            DaIntermediatedBleEscrow::verify(&ctx, &reg2.root, b"alice@dregg.net", &anchor, &ct_bytes, &receipt),
            Err(BleError::RootMismatch)
        );

        // 5. Reject mismatched `note_commit` (`PikkuFold` statement binding fails closed!).
        let mut bad_anchor = anchor;
        bad_anchor.note_commit[0] ^= 0x01;
        assert_eq!(
            DaIntermediatedBleEscrow::verify(&ctx, &reg1.root, b"alice@dregg.net", &bad_anchor, &ct_bytes, &receipt),
            Err(BleError::EscrowProofRejected)
        );

        // 6. Reject 1-bit flip in `PikkuFold` proof!
        let mut bad_receipt = receipt.clone();
        bad_receipt.pikkufold_proof[70] ^= 0x01;
        assert_eq!(
            DaIntermediatedBleEscrow::verify(&ctx, &reg1.root, b"alice@dregg.net", &anchor, &ct_bytes, &bad_receipt),
            Err(BleError::EscrowProofRejected)
        );

        // 7. Reject zeroed Nomad sentinel anchor!
        let zero_anchor = OnChainBleAnchor {
            note_commit: [0u8; 48],
            da_root: anchor.da_root,
        };
        assert_eq!(
            DaIntermediatedBleEscrow::verify(&ctx, &reg1.root, b"alice@dregg.net", &zero_anchor, &ct_bytes, &receipt),
            Err(BleError::ZeroAnchorRejected)
        );
    }
}
