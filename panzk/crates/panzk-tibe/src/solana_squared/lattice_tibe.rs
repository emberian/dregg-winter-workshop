// SPDX-License-Identifier: AGPL-3.0-or-later
//! Self-contained Erasure-Free Adaptive Lattice Threshold IBE (`pqtr-c1`, Flagship IV) for
//! unbounded Solana² mempool batches.
//!
//! One compact [`MasterPubKey`] (`31,296 B` at `P_R4096*`, **0 `.reg` files on disk**) seals
//! unbounded `(instance, epoch, seq, batch_id)` batches offline with **0 pre-trade
//! `GetSlotColumns` round-trips**. Post-lock extraction enforces `Lock`-before-`ω` (at most one
//! syndrome per `(epoch, seq)` strictly after `> 2/3`-stake lock), single-echo per pool,
//! interleaved RS-certified `ω` and `ζ` decoding with attributable off-polynomial blame, and
//! deterministic FO-reopening [`TibeKeyPart`] void-reserve settlement (`LatticeTibeMempool.lean`).
//!
//! 100% `no_std`/`alloc`-clean and `#![forbid(unsafe_code)]`: compiled identically inside
//! `panzk-zkvm` and inside `dreggference/web/wallet-ext/prover-wasm` (`SSQTIBE1` offline sealer
//! job, adding **0 bytes** to `wallet.wasm`).

#![forbid(unsafe_code)]
#![allow(clippy::needless_range_loop)]

extern crate alloc;

#[path = "lattice_tibe/field.rs"]
pub mod field;
#[path = "lattice_tibe/gauss.rs"]
pub mod gauss;
#[path = "lattice_tibe/ibe.rs"]
pub mod ibe;
#[path = "lattice_tibe/ntt.rs"]
pub mod ntt;
#[path = "lattice_tibe/pack.rs"]
pub mod pack;
#[path = "lattice_tibe/params.rs"]
pub mod params;
#[path = "lattice_tibe/protocol.rs"]
pub mod protocol;
#[path = "lattice_tibe/ring.rs"]
pub mod ring;
#[path = "lattice_tibe/rs.rs"]
pub mod rs;
#[path = "lattice_tibe/shamir.rs"]
pub mod shamir;

use alloc::string::String;
use alloc::vec::Vec;

pub use ibe::{
    BODY_OVERHEAD, C1Error, Ciphertext, IdentityKey, KeyBounds, MasterPubKey, Mpk, body_open,
    body_seal, decrypt, decrypt_with_seed, encrypt_with_seed, key_valid, reopen_with_seed,
};
pub use params::{C1Params, KEM_MSG_BITS, SetupError, TibeProfile, TibeSetup};
pub use protocol::{
    CertifiedOmega, CombineError, CombinedKey, DEM_OVERHEAD, DealerPoolPackage, DemError,
    EpochDkgOutput, LockGuard, LockGuardError, MasterSeatShare, PoolSampler, PoolShare, PreShare,
    RelShare, TibeBatchId, TibeEntry, TibeInvalid, TibeKeyPart, VoidSettled, build_key_part,
    certify_omega, check_key_part, combine_zeta, dealer_deal_pool, dem_key_commitment, dem_open,
    dem_seal, prep_envelope_key, public_epoch_seeds, receive_pool_share,
    receive_pool_share_weighted, row_on_polynomial, run_epoch_dkg, run_epoch_dkg_weighted,
    settle_void_reserves, w_digest,
};
pub use ring::{Hash32, Hasher, NttPoly, Poly, RingCtx};
pub use shamir::{COMBINATIONS, DecodeError, Decoded, ShamirCtx};

/// 8-byte job tag for offline client sealing inside `prover-wasm` (`prove(job)`).
pub const PROVER_SEAL_JOB_TAG: &[u8; 8] = b"SSQTIBE1";

/// Deterministic order binding prefix (`32 B`), mirroring `slot_encrypt::seal::bound`:
/// binds `(id_bytes, ticket, payer)` inside the encrypted plaintext so a ciphertext cannot be
/// replayed under another ticket or payer.
pub fn order_binding(id_bytes: &[u8], ticket: u32, payer: &[u8; 32]) -> Hash32 {
    Hasher::new(b"solana-squared.tibe.order/v1")
        .bytes(id_bytes)
        .u64(ticket as u64)
        .hash(payer)
        .finish()
}

/// Associated data binding `(ticket, payer)` to the KEM ciphertext and AEAD body.
pub fn order_aad(ticket: u32, payer: &[u8; 32]) -> [u8; 36] {
    let mut out = [0u8; 36];
    out[..4].copy_from_slice(&ticket.to_le_bytes());
    out[4..36].copy_from_slice(payer);
    out
}

/// Offline zero-round-trip client sealing job dispatched to `prover-wasm` (`SSQTIBE1`), keeping
/// `wallet.wasm` at 0 Brotli bytes of growth.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TibeSealJob {
    /// Self-describing [`MasterPubKey::to_bytes`] (`profile_tag || rho_a || rho_t || b`).
    pub mpk_bytes: Vec<u8>,
    /// Expected 32-byte [`MasterPubKey::digest`] pinned by the wallet.
    pub expected_mpk_digest: Hash32,
    /// 92-byte [`TibeBatchId::to_identity_bytes`] (or arbitrary identity bytes).
    pub id_bytes: Vec<u8>,
    /// Associated data (e.g. [`order_aad`]).
    pub aad: Vec<u8>,
    /// Fresh 32-byte single-use KEM seed supplied by the caller.
    pub seed: [u8; 32],
    /// Plaintext to seal (framed with [`order_binding`] by the caller when used for mempool orders).
    pub plaintext: Vec<u8>,
}

impl TibeSealJob {
    /// Encode as `SSQTIBE1 || expected_mpk_digest(32) || seed(32) || len(mpk):u32 || mpk || len(id):u32 || id || len(aad):u32 || aad || len(pt):u32 || pt`.
    pub fn to_bytes(&self) -> Vec<u8> {
        let cap = 8
            + 32
            + 32
            + 16
            + self.mpk_bytes.len()
            + self.id_bytes.len()
            + self.aad.len()
            + self.plaintext.len();
        let mut out = Vec::with_capacity(cap);
        out.extend_from_slice(PROVER_SEAL_JOB_TAG);
        out.extend_from_slice(&self.expected_mpk_digest);
        out.extend_from_slice(&self.seed);
        for slice in [
            self.mpk_bytes.as_slice(),
            self.id_bytes.as_slice(),
            self.aad.as_slice(),
            self.plaintext.as_slice(),
        ] {
            out.extend_from_slice(&(slice.len() as u32).to_le_bytes());
            out.extend_from_slice(slice);
        }
        out
    }

    /// Decode full tagged bytes (`SSQTIBE1 || payload`).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        let rest = bytes
            .strip_prefix(PROVER_SEAL_JOB_TAG)
            .ok_or_else(|| String::from("missing SSQTIBE1 tag in TIBE seal job"))?;
        Self::from_payload(rest)
    }

    /// Decode the payload strictly after the 8-byte `SSQTIBE1` tag.
    pub fn from_payload(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() < 64 {
            return Err("truncated TIBE seal job".into());
        }
        let expected_mpk_digest: Hash32 = bytes[..32].try_into().unwrap();
        let seed: [u8; 32] = bytes[32..64].try_into().unwrap();
        let mut pos = 64usize;
        let mut take = |max: usize| -> Result<Vec<u8>, String> {
            if pos + 4 > bytes.len() {
                return Err("truncated TIBE seal job length".into());
            }
            let n = u32::from_le_bytes(bytes[pos..pos + 4].try_into().unwrap()) as usize;
            pos += 4;
            if n > max || pos + n > bytes.len() {
                return Err("truncated or oversized TIBE seal job field".into());
            }
            let v = bytes[pos..pos + n].to_vec();
            pos += n;
            Ok(v)
        };
        let mpk_bytes = take(64 * 1024)?;
        let id_bytes = take(4 * 1024)?;
        let aad = take(4 * 1024)?;
        let plaintext = take(1024 * 1024)?;
        if pos != bytes.len() {
            return Err("trailing bytes in TIBE seal job".into());
        }
        if seed == [0u8; 32] {
            return Err("zero seed refused in TIBE seal job".into());
        }
        Ok(Self {
            mpk_bytes,
            expected_mpk_digest,
            id_bytes,
            aad,
            seed,
            plaintext,
        })
    }

    /// Execute offline TIBE sealing, verifying `mpk.digest() == expected_mpk_digest`, and return
    /// canonical flat ciphertext bytes (`Ciphertext::to_bytes`).
    pub fn execute(&self) -> Result<Vec<u8>, String> {
        let key = MasterPubKey::from_bytes(&self.mpk_bytes)
            .ok_or_else(|| String::from("malformed TIBE master public key"))?;
        if !gauss::ct_eq(&key.digest(), &self.expected_mpk_digest) {
            return Err("TIBE master public key digest does not match pinned digest".into());
        }
        let ring = RingCtx::new(key.profile.params());
        let mpk = Mpk::new(&ring, key);
        let ct = encrypt_with_seed(&ring, &mpk, &self.id_bytes, &self.plaintext, &self.aad, self.seed);
        Ok(ct.to_bytes())
    }
}
