//! Post-quantum `MicroVoleith` Run Proof over the **Law #1 single-source Lean-emitted `SLBC`
//! circuit** (`Dreggference.FlappyRunSlabEmit` -> `descriptors/flappy_run_v1.slbc`), `DRGPOOL5`
//! `ShieldedCoReceiptTerms` Bounty Pot binding, and canonical bounded wire codec (`FDRP0002`).
//!
//! Closes `FD-01`, `FD-04`, `FD-06`, `FD-09`, `FD-10`, `FUNGUS-03`, `FUNGUS-04`, and `SEC-01`:
//! - Zero handwritten Rust circuit rows — 100% single-source Lean-emitted `LoadedSlabCircuit`;
//! - Full cryptographic VK digest (`TurboSHAKE256("FLAPPY_DREGGON/SLBC_VK/v2" || circ.digest50())`);
//! - Real private entropy for creator/winner `DRGPOOL5` owner roots, escrow nonce, fill secret, and salt;
//! - Full-width 35-word public I/O (`ticks: u64`, `crystals: u32`, `portals: u32`, `bounty_amount: u64`,
//!   `causal_vole_root: [u8; 32]`, `prover_pk_commit: [u8; 32]`) with zero truncation;
//! - Canonical bounded wire codec (`SealedRunProof::to_bytes` / `from_bytes`) and relying-party
//!   verifier (`verify_sealed_run_proof_against_expected`) returning freshly computed security metadata!

use std::sync::OnceLock;

use dreggference_wire::coreceipt_flash::ShieldedCoReceiptTerms;
use dreggference_wire::pool5::{pool5_owner_root, pool5_pk_prf};
use dsig_field::keccak::{RC12, TurboShake256, round};
use dsig_field::rng::XofRng;
use dsig_slab::micro_voleith::{
    MicroVoleithError, MicroVoleithProfile, MicroVoleithProof, MicroVoleithProver,
};
use dsig_slab::slab_circuit::LoadedSlabCircuit;

use crate::dungeon::TS256_DOMAIN;

/// Authoritative Lean-emitted `SLBC` binary artifact from `Dreggference.FlappyRunSlabEmit`.
pub const FLAPPY_RUN_SLBC: &[u8] = include_bytes!("../descriptors/flappy_run_v1.slbc");

/// Canonical wire magic for portable `SealedRunProof` payloads (`FDRP0002`).
pub const SEALED_RUN_WIRE_MAGIC: &[u8; 8] = b"FDRP0002";
/// Hard upper bound on serialized `MicroVoleithProof` length inside `FDRP0002` (512 KiB).
pub const MAX_SEALED_PROOF_BYTES: usize = 512 * 1024;

const PFX_PROVER_PK: &[u8] = b"FDPK001";
const PFX_STAGE1: &[u8] = b"FDRUN1A";
const PFX_STAGE2: &[u8] = b"FDRUN1B";

#[inline]
fn zeroize_bytes(buf: &mut [u8]) {
    for b in buf.iter_mut() {
        // SAFETY: valid writable reference to `u8`.
        unsafe { core::ptr::write_volatile(b, 0) };
    }
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

#[inline]
fn zeroize_u64s(buf: &mut [u64]) {
    for w in buf.iter_mut() {
        // SAFETY: valid writable reference to `u64`.
        unsafe { core::ptr::write_volatile(w, 0) };
    }
    core::sync::atomic::compiler_fence(core::sync::atomic::Ordering::SeqCst);
}

/// Structured verification/sealing error for Flappy DREGGon post-quantum run proofs.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RunProofError {
    BadWireFormat,
    InvalidBountyConfig(&'static str),
    ExpectedDungeonMismatch,
    ExpectedEscrowMismatch,
    ExpectedProverKeyMismatch,
    PolicyMismatch(&'static str),
    MicroVoleith(MicroVoleithError),
}

impl From<MicroVoleithError> for RunProofError {
    fn from(e: MicroVoleithError) -> Self {
        Self::MicroVoleith(e)
    }
}

/// Cached Lean-emitted `LoadedSlabCircuit` (`Dreggference.FlappyRunSlabEmit`).
pub fn flappy_run_circuit() -> &'static LoadedSlabCircuit {
    static CIRC: OnceLock<LoadedSlabCircuit> = OnceLock::new();
    CIRC.get_or_init(|| {
        LoadedSlabCircuit::from_slbc_bytes(FLAPPY_RUN_SLBC)
            .expect("Lean-emitted flappy_run_v1.slbc decodes cleanly")
    })
}

/// Canonical 32-byte verifier-key digest committing to the FULL Lean-emitted `LoadedSlabCircuit`
/// (`circ.digest50()` hashes every word, row, shift, constant, and pub_io pin, closing `FD-06`).
pub fn flappy_run_vk_digest() -> [u8; 32] {
    let circ = flappy_run_circuit();
    vk_digest_for_circuit(circ)
}

/// Compute canonical VK digest for any `LoadedSlabCircuit` (used by tamper/mutation tests).
pub fn vk_digest_for_circuit(circ: &LoadedSlabCircuit) -> [u8; 32] {
    let mut h = TurboShake256::new(TS256_DOMAIN);
    h.absorb(b"FLAPPY_DREGGON/SLBC_VK/v2");
    h.absorb(circ.digest50());
    let mut out = [0u8; 32];
    h.squeeze(&mut out);
    out
}

/// Compute the public prover key anchor commitment `TurboSHAKE256("FDPK001" || prover_secret || dungeon_root)`
/// proven in-circuit by `Dreggference.FlappyRunSlabEmit` (`FD-01`).
pub fn compute_prover_pk_commit(prover_secret: &[u8; 32], dungeon_root: &[u8; 32]) -> [u8; 32] {
    let mut words = [0u64; 8];
    for i in 0..4 {
        words[i] = load_le64(&prover_secret[8 * i..8 * i + 8]);
        words[4 + i] = load_le64(&dungeon_root[8 * i..8 * i + 8]);
    }
    let (_, digest) = ts256_one_block_trace(PFX_PROVER_PK, &words);
    zeroize_u64s(&mut words);
    digest
}

/// Public statement & `DRGPOOL5` shielded bounty escrow configuration attached to a run.
///
/// All secret keys (`creator_sk`, `winner_sk`, `fill_secret`, `note_salt`) are derived from real
/// CSPRNG/passkey entropy and zeroized immediately after producing public commitments (`FD-04`, `SEC-01`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BountyEscrowConfig {
    pub enabled: bool,
    /// Bounty pot in micro-DRG (`1_000_000` = `1.0 DRG`). Must be `> 0` whenever `enabled == true` (`FD-10`).
    pub bounty_amount: u64,
    /// Shielded creator `owner_root` (derived via `DRGPOOL5` `pool5_owner_root`).
    pub creator_owner_root: [u8; 32],
    /// Shielded winner `owner_root` receiving the bounty claim witness on clear.
    pub winner_owner_root: [u8; 32],
    /// Unique per-escrow random 32-byte nonce (never reused across runs, `FD-04`).
    pub nonce: [u8; 32],
    /// Public `DRGPOOL5` `ShieldedCoReceiptTerms::app_tag()` (serves as canonical `escrow_id`).
    pub bounty_app_tag: [u8; 32],
    /// Shielded escrow initial note commitment (opened only with the private CSPRNG `fill_secret` + `salt`).
    pub bounty_note_commitment: [u8; 32],
}

impl BountyEscrowConfig {
    /// Construct a `DRGPOOL5` shielded bounty escrow from real private CSPRNG/passkey entropy (`FD-04`).
    ///
    /// Rejects `enabled && bounty_amount == 0` (`FD-10`) and zeroizes all temporary secret key
    /// material before returning (`SEC-01`).
    #[allow(clippy::too_many_arguments)]
    pub fn new_with_entropy(
        dungeon_root: &[u8; 32],
        bounty_amount: u64,
        enabled: bool,
        creator_wallet_entropy: &[u8; 32],
        winner_wallet_entropy: &[u8; 32],
        escrow_nonce: [u8; 32],
        mut fill_secret: [u8; 32],
        mut note_salt: [u8; 24],
    ) -> Result<Self, RunProofError> {
        if enabled && bounty_amount == 0 {
            zeroize_bytes(&mut fill_secret);
            zeroize_bytes(&mut note_salt);
            return Err(RunProofError::InvalidBountyConfig(
                "Enabled bounty pot must have bounty_amount > 0",
            ));
        }
        let mut creator_sk = ts256_kdf(b"FLAPPY_DREGGON/CREATOR_SK/v2", creator_wallet_entropy, dungeon_root);
        let mut creator_guard = ts256_kdf(b"FLAPPY_DREGGON/CREATOR_GUARD/v2", creator_wallet_entropy, dungeon_root);
        let creator_owner_root = pool5_owner_root(&pool5_pk_prf(&creator_sk), &creator_guard);
        zeroize_bytes(&mut creator_sk);
        zeroize_bytes(&mut creator_guard);

        let mut winner_sk = ts256_kdf(b"FLAPPY_DREGGON/WINNER_SK/v2", winner_wallet_entropy, &escrow_nonce);
        let mut winner_guard = ts256_kdf(b"FLAPPY_DREGGON/WINNER_GUARD/v2", winner_wallet_entropy, &escrow_nonce);
        let winner_owner_root = pool5_owner_root(&pool5_pk_prf(&winner_sk), &winner_guard);
        zeroize_bytes(&mut winner_sk);
        zeroize_bytes(&mut winner_guard);

        let sell_mint = ts256_tag(b"FLAPPY_DREGGON/MINT/DRG/v1", b"DRGPOOL5");
        let buy_mint = ts256_tag(b"FLAPPY_DREGGON/MINT/RUN_RECEIPT/v1", b"DRGPOOL5");
        let terms_sell = if enabled { bounty_amount } else { 1 };
        let terms = ShieldedCoReceiptTerms {
            sell_mint,
            buy_mint,
            total_sell: terms_sell,
            start_min_buy: 1,
            end_min_buy: 1,
            auction_start_slot: 1_000,
            auction_end_slot: 1_000,
            expiry_slot: 10_000_000,
            min_lot: 1,
            receive_precommit: winner_owner_root,
            owner_root: creator_owner_root,
            predicate_vk_digest: flappy_run_vk_digest(),
            linked_context_digest: *dungeon_root,
            nonce: escrow_nonce,
        };
        if terms.validate().is_err() {
            zeroize_bytes(&mut fill_secret);
            zeroize_bytes(&mut note_salt);
            return Err(RunProofError::InvalidBountyConfig("ShieldedCoReceiptTerms validation failed"));
        }
        let bounty_app_tag = terms.app_tag();
        let bounty_note_commitment = terms.initial_note(&fill_secret, note_salt).commitment();
        zeroize_bytes(&mut fill_secret);
        zeroize_bytes(&mut note_salt);

        Ok(Self {
            enabled,
            bounty_amount: if enabled { bounty_amount } else { 0 },
            creator_owner_root,
            winner_owner_root,
            nonce: escrow_nonce,
            bounty_app_tag,
            bounty_note_commitment,
        })
    }
}

/// Complete public & private inputs required to seal a Flappy DREGGon run into a
/// post-quantum `MicroVoleithProof` over the Lean-emitted `SLBC` circuit.
pub struct RunSealInput {
    pub dungeon_merkle_root: [u8; 32],
    pub input_tape_commit: [u8; 32],
    pub causal_vole_root: [u8; 32],
    pub bitmap_high_water: u64,
    pub bitmap_tail: [u64; 8],
    pub final_score: u32,
    pub ticks: u64,
    pub crystals: u32,
    pub portals: u32,
    pub cleared: bool,
    pub bounty: BountyEscrowConfig,
    /// Private 32-byte prover witness anchor secret (never exposed in `pub_io`; zeroized on Drop).
    pub prover_secret: [u8; 32],
}

impl Drop for RunSealInput {
    fn drop(&mut self) {
        zeroize_bytes(&mut self.prover_secret);
    }
}

/// Portable, canonical post-quantum `MicroVoleith` Run Proof + `DRGPOOL5` Bounty Binding (`FDRP0002`).
///
/// Note: security telemetry (`qrom_security_bits`, `rbr_bits`) is NEVER trusted from the wire;
/// verifiers always recompute it fresh in [`VerifiedRunAttestation`] (`FD-10`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SealedRunProof {
    pub profile: MicroVoleithProfile,
    pub dungeon_merkle_root: [u8; 32],
    pub input_tape_commit: [u8; 32],
    pub causal_vole_root: [u8; 32],
    pub bitmap_high_water: u64,
    pub bitmap_tail: [u64; 8],
    pub final_score: u32,
    pub ticks: u64,
    pub crystals: u32,
    pub portals: u32,
    pub cleared: bool,
    pub bounty_enabled: bool,
    pub bounty_claimable: bool,
    pub bounty_amount: u64,
    pub winner_owner_root: [u8; 32],
    pub bounty_app_tag: [u8; 32],
    pub bounty_note_commitment: [u8; 32],
    pub prover_pk_commit: [u8; 32],
    pub run_attestation_digest: [u8; 32],
    pub proof_bytes: Vec<u8>,
}

/// Verifier-recomputed attestation returned on successful cryptographic verification (`FD-10`).
#[derive(Clone, Debug, PartialEq)]
pub struct VerifiedRunAttestation {
    pub profile: MicroVoleithProfile,
    pub dungeon_merkle_root: [u8; 32],
    pub input_tape_commit: [u8; 32],
    pub causal_vole_root: [u8; 32],
    pub bounty_app_tag: [u8; 32],
    pub winner_owner_root: [u8; 32],
    pub prover_pk_commit: [u8; 32],
    pub run_attestation_digest: [u8; 32],
    pub final_score: u32,
    pub ticks: u64,
    pub crystals: u32,
    pub portals: u32,
    pub cleared: bool,
    pub bounty_enabled: bool,
    pub bounty_claimable: bool,
    pub bounty_amount: u64,
    pub proof_bytes_len: usize,
    pub qrom_security_bits: f64,
    pub rbr_bits: [f64; 3],
}

impl SealedRunProof {
    /// Canonical bounded binary serialization (`FDRP0002`, `FUNGUS-04`).
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(420 + self.proof_bytes.len());
        out.extend_from_slice(SEALED_RUN_WIRE_MAGIC);
        out.push(self.profile.id());
        out.extend_from_slice(&self.dungeon_merkle_root);
        out.extend_from_slice(&self.input_tape_commit);
        out.extend_from_slice(&self.causal_vole_root);
        out.extend_from_slice(&self.bitmap_high_water.to_le_bytes());
        for &w in &self.bitmap_tail {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out.extend_from_slice(&self.final_score.to_le_bytes());
        out.extend_from_slice(&self.ticks.to_le_bytes());
        out.extend_from_slice(&self.crystals.to_le_bytes());
        out.extend_from_slice(&self.portals.to_le_bytes());
        out.push(u8::from(self.cleared));
        out.push(u8::from(self.bounty_enabled));
        out.push(u8::from(self.bounty_claimable));
        out.extend_from_slice(&self.bounty_amount.to_le_bytes());
        out.extend_from_slice(&self.winner_owner_root);
        out.extend_from_slice(&self.bounty_app_tag);
        out.extend_from_slice(&self.bounty_note_commitment);
        out.extend_from_slice(&self.prover_pk_commit);
        out.extend_from_slice(&self.run_attestation_digest);
        out.extend_from_slice(&(self.proof_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.proof_bytes);
        out
    }

    /// Strict bounded binary decoder (`FDRP0002`): validates magic, flags, and remaining byte count
    /// before allocating (`FUNGUS-04`).
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, RunProofError> {
        let mut pos = 0usize;
        let take = |pos: &mut usize, n: usize| -> Result<&[u8], RunProofError> {
            if bytes.len().saturating_sub(*pos) < n {
                return Err(RunProofError::BadWireFormat);
            }
            let s = &bytes[*pos..*pos + n];
            *pos += n;
            Ok(s)
        };
        if take(&mut pos, 8)? != SEALED_RUN_WIRE_MAGIC {
            return Err(RunProofError::BadWireFormat);
        }
        let profile = MicroVoleithProfile::from_id(take(&mut pos, 1)?[0])
            .ok_or(RunProofError::BadWireFormat)?;
        let take32 = |pos: &mut usize| -> Result<[u8; 32], RunProofError> {
            take(pos, 32)?.try_into().map_err(|_| RunProofError::BadWireFormat)
        };
        let take_u64 = |pos: &mut usize| -> Result<u64, RunProofError> {
            Ok(u64::from_le_bytes(take(pos, 8)?.try_into().map_err(|_| RunProofError::BadWireFormat)?))
        };
        let take_u32 = |pos: &mut usize| -> Result<u32, RunProofError> {
            Ok(u32::from_le_bytes(take(pos, 4)?.try_into().map_err(|_| RunProofError::BadWireFormat)?))
        };
        let take_bool = |pos: &mut usize| -> Result<bool, RunProofError> {
            match take(pos, 1)?[0] {
                0 => Ok(false),
                1 => Ok(true),
                _ => Err(RunProofError::BadWireFormat),
            }
        };

        let dungeon_merkle_root = take32(&mut pos)?;
        let input_tape_commit = take32(&mut pos)?;
        let causal_vole_root = take32(&mut pos)?;
        let bitmap_high_water = take_u64(&mut pos)?;
        let mut bitmap_tail = [0u64; 8];
        for slot in &mut bitmap_tail {
            *slot = take_u64(&mut pos)?;
        }
        let final_score = take_u32(&mut pos)?;
        let ticks = take_u64(&mut pos)?;
        let crystals = take_u32(&mut pos)?;
        let portals = take_u32(&mut pos)?;
        let cleared = take_bool(&mut pos)?;
        let bounty_enabled = take_bool(&mut pos)?;
        let bounty_claimable = take_bool(&mut pos)?;
        let bounty_amount = take_u64(&mut pos)?;
        let winner_owner_root = take32(&mut pos)?;
        let bounty_app_tag = take32(&mut pos)?;
        let bounty_note_commitment = take32(&mut pos)?;
        let prover_pk_commit = take32(&mut pos)?;
        let run_attestation_digest = take32(&mut pos)?;
        let proof_len = take_u32(&mut pos)? as usize;
        if proof_len == 0 || proof_len > MAX_SEALED_PROOF_BYTES || bytes.len() - pos != proof_len {
            return Err(RunProofError::BadWireFormat);
        }
        let proof_bytes = take(&mut pos, proof_len)?.to_vec();

        Ok(Self {
            profile,
            dungeon_merkle_root,
            input_tape_commit,
            causal_vole_root,
            bitmap_high_water,
            bitmap_tail,
            final_score,
            ticks,
            crystals,
            portals,
            cleared,
            bounty_enabled,
            bounty_claimable,
            bounty_amount,
            winner_owner_root,
            bounty_app_tag,
            bounty_note_commitment,
            prover_pk_commit,
            run_attestation_digest,
            proof_bytes,
        })
    }

    /// Canonical replay-prevention nullifier for bounty settlement on `dreggfi-devnetd`:
    /// `TurboSHAKE256("FLAPPY_DREGGON/BOUNTY_NF/v1" || bounty_app_tag || dungeon_root || input_tape_commit || run_attestation_digest)`.
    pub fn bounty_nullifier(&self) -> [u8; 32] {
        let mut h = TurboShake256::new(TS256_DOMAIN);
        h.absorb(b"FLAPPY_DREGGON/BOUNTY_NF/v1");
        h.absorb(&self.bounty_app_tag);
        h.absorb(&self.dungeon_merkle_root);
        h.absorb(&self.input_tape_commit);
        h.absorb(&self.run_attestation_digest);
        let mut out = [0u8; 32];
        h.squeeze(&mut out);
        out
    }

    /// Verify serialized `FDRP0002` bytes against caller-expected `(expected_dungeon_root,
    /// expected_escrow_id, expected_prover_pk_commit)` anchors (`FUNGUS-04`, `FD-01`, `FD-10`).
    pub fn verify_against_expected(
        bytes: &[u8],
        expected_dungeon_root: &[u8; 32],
        expected_escrow_id: &[u8; 32],
        expected_prover_pk_commit: Option<&[u8; 32]>,
    ) -> Result<VerifiedRunAttestation, RunProofError> {
        let decoded = Self::from_bytes(bytes)?;
        verify_sealed_run_proof(
            &decoded,
            expected_dungeon_root,
            expected_escrow_id,
            expected_prover_pk_commit,
            None,
        )
    }
}

#[inline]
fn load_le64(b: &[u8]) -> u64 {
    u64::from_le_bytes(b.try_into().unwrap())
}

#[inline]
fn ts256_tag(domain: &[u8], body: &[u8]) -> [u8; 32] {
    let mut h = TurboShake256::new(TS256_DOMAIN);
    h.absorb(domain);
    h.absorb(body);
    let mut out = [0u8; 32];
    h.squeeze(&mut out);
    out
}

#[inline]
fn ts256_kdf(domain: &[u8], secret: &[u8; 32], salt: &[u8; 32]) -> [u8; 32] {
    let mut h = TurboShake256::new(TS256_DOMAIN);
    h.absorb(domain);
    h.absorb(secret);
    h.absorb(salt);
    let mut out = [0u8; 32];
    h.squeeze(&mut out);
    out
}

/// Exact single-block `TurboSHAKE256` (`Keccak-p[1600, 12]`, `domain = 0x1F`) trace matching
/// `Dsig.Compiler.SlabDsl.turboShake1BlockW` word-for-word (`325` state words + 32-byte digest).
fn ts256_one_block_trace(pfx: &[u8], words: &[u64]) -> ([u64; 325], [u8; 32]) {
    let total_bytes = pfx.len() + words.len() * 8;
    assert!(total_bytes <= 135, "single-block TurboSHAKE256 requires <= 135 bytes");
    let mut block = [0u8; 136];
    block[..pfx.len()].copy_from_slice(pfx);
    for (i, &w) in words.iter().enumerate() {
        let off = pfx.len() + 8 * i;
        block[off..off + 8].copy_from_slice(&w.to_le_bytes());
    }
    block[total_bytes] ^= TS256_DOMAIN;
    block[135] ^= 0x80;

    let mut st = [0u64; 25];
    for lane in 0..17 {
        st[lane] = load_le64(&block[8 * lane..8 * lane + 8]);
    }
    let mut trace = [0u64; 325];
    trace[..25].copy_from_slice(&st);
    for (r, &rc) in RC12.iter().enumerate() {
        round(&mut st, rc);
        trace[(r + 1) * 25..(r + 2) * 25].copy_from_slice(&st);
    }
    let mut digest = [0u8; 32];
    for i in 0..4 {
        digest[8 * i..8 * i + 8].copy_from_slice(&st[i].to_le_bytes());
    }
    zeroize_bytes(&mut block);
    zeroize_u64s(&mut st);
    (trace, digest)
}

#[inline]
fn is_nonzero_carry_and_mask(x: u64) -> (u64, u64) {
    if x == 0 {
        (0, 0)
    } else {
        (u64::MAX << x.trailing_zeros(), u64::MAX)
    }
}

#[inline]
const fn pack_crystals_portals(crystals: u32, portals: u32) -> u64 {
    (crystals as u64) | ((portals as u64) << 32)
}

#[allow(clippy::too_many_arguments)]
fn build_slbc_pub_io(
    dungeon_root: &[u8; 32],
    input_tape_commit: &[u8; 32],
    causal_vole_root: &[u8; 32],
    bounty_app_tag: &[u8; 32],
    winner_owner_root: &[u8; 32],
    prover_pk_commit: &[u8; 32],
    attestation_digest: &[u8; 32],
    final_score: u32,
    ticks: u64,
    crystals: u32,
    portals: u32,
    bounty_amount: u64,
    cleared: bool,
    bounty_enabled: bool,
    bounty_claimable: bool,
) -> [u64; 35] {
    let mut pub_io = [0u64; 35];
    for i in 0..4 {
        pub_io[i] = load_le64(&dungeon_root[8 * i..8 * i + 8]);
        pub_io[4 + i] = load_le64(&input_tape_commit[8 * i..8 * i + 8]);
        pub_io[8 + i] = load_le64(&causal_vole_root[8 * i..8 * i + 8]);
        pub_io[12 + i] = load_le64(&bounty_app_tag[8 * i..8 * i + 8]);
        pub_io[16 + i] = load_le64(&winner_owner_root[8 * i..8 * i + 8]);
        pub_io[20 + i] = load_le64(&prover_pk_commit[8 * i..8 * i + 8]);
        pub_io[24 + i] = load_le64(&attestation_digest[8 * i..8 * i + 8]);
    }
    pub_io[28] = final_score as u64;
    pub_io[29] = ticks;
    pub_io[30] = pack_crystals_portals(crystals, portals);
    pub_io[31] = bounty_amount;
    pub_io[32] = u64::from(cleared);
    pub_io[33] = u64::from(bounty_enabled);
    pub_io[34] = u64::from(bounty_claimable);
    pub_io
}

#[allow(clippy::too_many_arguments)]
fn encode_run_context(
    dungeon_root: &[u8; 32],
    input_tape_commit: &[u8; 32],
    causal_vole_root: &[u8; 32],
    bitmap_high_water: u64,
    bitmap_tail: &[u64; 8],
    final_score: u32,
    ticks: u64,
    crystals: u32,
    portals: u32,
    cleared: bool,
    bounty_enabled: bool,
    bounty_claimable: bool,
    bounty_amount: u64,
    winner_owner_root: &[u8; 32],
    bounty_app_tag: &[u8; 32],
    bounty_note_commitment: &[u8; 32],
    prover_pk_commit: &[u8; 32],
    run_attestation_digest: &[u8; 32],
) -> Vec<u8> {
    let mut out = Vec::with_capacity(384);
    out.extend_from_slice(b"FLAPPY_DREGGON/RUN_SEAL/v2");
    out.extend_from_slice(dungeon_root);
    out.extend_from_slice(input_tape_commit);
    out.extend_from_slice(causal_vole_root);
    out.extend_from_slice(&bitmap_high_water.to_le_bytes());
    for &w in bitmap_tail {
        out.extend_from_slice(&w.to_le_bytes());
    }
    out.extend_from_slice(&final_score.to_le_bytes());
    out.extend_from_slice(&ticks.to_le_bytes());
    out.extend_from_slice(&crystals.to_le_bytes());
    out.extend_from_slice(&portals.to_le_bytes());
    out.push(u8::from(cleared));
    out.push(u8::from(bounty_enabled));
    out.push(u8::from(bounty_claimable));
    out.extend_from_slice(&bounty_amount.to_le_bytes());
    out.extend_from_slice(winner_owner_root);
    out.extend_from_slice(bounty_app_tag);
    out.extend_from_slice(bounty_note_commitment);
    out.extend_from_slice(prover_pk_commit);
    out.extend_from_slice(run_attestation_digest);
    out
}

/// Seal a Flappy DREGGon run into a real post-quantum `MicroVoleithProof` over the single-source
/// Lean-emitted `SLBC` circuit (`flappy_run_v1.slbc`), using WebCrypto entropy (`seed32`).
pub fn seal_run_proof(
    profile: MicroVoleithProfile,
    input: &RunSealInput,
    mut seed32: [u8; 32],
) -> Result<SealedRunProof, RunProofError> {
    if seed32 == [0u8; 32] {
        return Err(RunProofError::InvalidBountyConfig("Zero CSPRNG seed rejected"));
    }
    let bounty_enabled = input.bounty.enabled;
    if bounty_enabled && input.bounty.bounty_amount == 0 {
        zeroize_bytes(&mut seed32);
        return Err(RunProofError::InvalidBountyConfig(
            "Enabled bounty pot must have bounty_amount > 0",
        ));
    }
    if input.cleared && input.ticks == 0 {
        zeroize_bytes(&mut seed32);
        return Err(RunProofError::PolicyMismatch("Cleared run must have ticks > 0"));
    }
    let bounty_claimable = input.cleared && bounty_enabled;
    let circ = flappy_run_circuit();

    let mut secret_words = [0u64; 4];
    let mut dungeon_words = [0u64; 4];
    let mut tape_words = [0u64; 4];
    let mut causal_words = [0u64; 4];
    let mut app_tag_words = [0u64; 4];
    let mut winner_words = [0u64; 4];
    for i in 0..4 {
        secret_words[i] = load_le64(&input.prover_secret[8 * i..8 * i + 8]);
        dungeon_words[i] = load_le64(&input.dungeon_merkle_root[8 * i..8 * i + 8]);
        tape_words[i] = load_le64(&input.input_tape_commit[8 * i..8 * i + 8]);
        causal_words[i] = load_le64(&input.causal_vole_root[8 * i..8 * i + 8]);
        app_tag_words[i] = load_le64(&input.bounty.bounty_app_tag[8 * i..8 * i + 8]);
        winner_words[i] = load_le64(&input.bounty.winner_owner_root[8 * i..8 * i + 8]);
    }

    // Perm 1: `prover_pk_commit = TurboSHAKE256("FDPK001" || prover_secret || dungeon_root)`
    let mut pk_in = [0u64; 8];
    pk_in[0..4].copy_from_slice(&secret_words);
    pk_in[4..8].copy_from_slice(&dungeon_words);
    let (mut pk_trace, prover_pk_commit) = ts256_one_block_trace(PFX_PROVER_PK, &pk_in);
    zeroize_u64s(&mut pk_in);

    // Perm 2: `h1 = TurboSHAKE256("FDRUN1A" || prover_secret || dungeon_root || tape || causal_root)`
    let mut s1_in = [0u64; 16];
    s1_in[0..4].copy_from_slice(&secret_words);
    s1_in[4..8].copy_from_slice(&dungeon_words);
    s1_in[8..12].copy_from_slice(&tape_words);
    s1_in[12..16].copy_from_slice(&causal_words);
    let (mut s1_trace, h1_digest) = ts256_one_block_trace(PFX_STAGE1, &s1_in);
    zeroize_u64s(&mut s1_in);

    // Perm 3: `attestation_digest = TurboSHAKE256("FDRUN1B" || h1 || app_tag || winner || score || ticks || cp || amount)`
    let mut s2_in = [0u64; 16];
    for i in 0..4 {
        s2_in[i] = load_le64(&h1_digest[8 * i..8 * i + 8]);
    }
    s2_in[4..8].copy_from_slice(&app_tag_words);
    s2_in[8..12].copy_from_slice(&winner_words);
    s2_in[12] = input.final_score as u64;
    s2_in[13] = input.ticks;
    s2_in[14] = pack_crystals_portals(input.crystals, input.portals);
    s2_in[15] = input.bounty.bounty_amount;
    let (mut s2_trace, run_attestation_digest) = ts256_one_block_trace(PFX_STAGE2, &s2_in);
    zeroize_u64s(&mut s2_in);

    let pub_io = build_slbc_pub_io(
        &input.dungeon_merkle_root,
        &input.input_tape_commit,
        &input.causal_vole_root,
        &input.bounty.bounty_app_tag,
        &input.bounty.winner_owner_root,
        &prover_pk_commit,
        &run_attestation_digest,
        input.final_score,
        input.ticks,
        input.crystals,
        input.portals,
        input.bounty.bounty_amount,
        input.cleared,
        bounty_enabled,
        bounty_claimable,
    );

    let (amt_carry, amt_nz_mask) = is_nonzero_carry_and_mask(input.bounty.bounty_amount);
    let (ticks_carry, ticks_nz_mask) = is_nonzero_carry_and_mask(input.ticks);

    // Assemble the exact 1,018-word witness matching `Dreggference.FlappyRunSlabEmit.flappyRunCircuit`!
    let mut witness = Vec::with_capacity(circ.num_words());
    witness.extend_from_slice(&pub_io); // 0..35
    witness.extend_from_slice(&secret_words); // 35..39
    witness.push(amt_carry); // 39
    witness.push(amt_nz_mask); // 40
    witness.push(ticks_carry); // 41
    witness.push(ticks_nz_mask); // 42
    witness.extend_from_slice(&pk_trace); // 43..368
    witness.extend_from_slice(&s1_trace); // 368..693
    witness.extend_from_slice(&s2_trace); // 693..1018

    zeroize_u64s(&mut secret_words);
    zeroize_u64s(&mut pk_trace);
    zeroize_u64s(&mut s1_trace);
    zeroize_u64s(&mut s2_trace);

    let context = encode_run_context(
        &input.dungeon_merkle_root,
        &input.input_tape_commit,
        &input.causal_vole_root,
        input.bitmap_high_water,
        &input.bitmap_tail,
        input.final_score,
        input.ticks,
        input.crystals,
        input.portals,
        input.cleared,
        bounty_enabled,
        bounty_claimable,
        input.bounty.bounty_amount,
        &input.bounty.winner_owner_root,
        &input.bounty.bounty_app_tag,
        &input.bounty.bounty_note_commitment,
        &prover_pk_commit,
        &run_attestation_digest,
    );

    let mut rng = XofRng::from_seed(seed32);
    zeroize_bytes(&mut seed32);
    let proof_res = MicroVoleithProver::prove_slab_circuit_with_rng(
        profile, circ, &pub_io, &witness, &context, &mut rng,
    );
    zeroize_u64s(&mut witness);
    let proof = proof_res?;

    Ok(SealedRunProof {
        profile,
        dungeon_merkle_root: input.dungeon_merkle_root,
        input_tape_commit: input.input_tape_commit,
        causal_vole_root: input.causal_vole_root,
        bitmap_high_water: input.bitmap_high_water,
        bitmap_tail: input.bitmap_tail,
        final_score: input.final_score,
        ticks: input.ticks,
        crystals: input.crystals,
        portals: input.portals,
        cleared: input.cleared,
        bounty_enabled,
        bounty_claimable,
        bounty_amount: input.bounty.bounty_amount,
        winner_owner_root: input.bounty.winner_owner_root,
        bounty_app_tag: input.bounty.bounty_app_tag,
        bounty_note_commitment: input.bounty.bounty_note_commitment,
        prover_pk_commit,
        run_attestation_digest,
        proof_bytes: proof.to_bytes(),
    })
}

/// Verify a `SealedRunProof` against caller-supplied expected `(expected_dungeon_root,
/// expected_escrow_id, expected_prover_pk_commit)` via the Lean-emitted `SLBC` circuit, returning
/// freshly recomputed security metadata (`FD-01`, `FD-06`, `FD-10`, `FUNGUS-04`).
pub fn verify_sealed_run_proof(
    sealed: &SealedRunProof,
    expected_dungeon_root: &[u8; 32],
    expected_escrow_id: &[u8; 32],
    expected_prover_pk_commit: Option<&[u8; 32]>,
    override_score: Option<u32>,
) -> Result<VerifiedRunAttestation, RunProofError> {
    if &sealed.dungeon_merkle_root != expected_dungeon_root {
        return Err(RunProofError::ExpectedDungeonMismatch);
    }
    if &sealed.bounty_app_tag != expected_escrow_id {
        return Err(RunProofError::ExpectedEscrowMismatch);
    }
    if let Some(exp_pk) = expected_prover_pk_commit {
        if &sealed.prover_pk_commit != exp_pk {
            return Err(RunProofError::ExpectedProverKeyMismatch);
        }
    }
    if sealed.bounty_enabled && sealed.bounty_amount == 0 {
        return Err(RunProofError::PolicyMismatch("Enabled bounty cannot have zero amount"));
    }
    if sealed.bounty_claimable != (sealed.cleared && sealed.bounty_enabled) {
        return Err(RunProofError::PolicyMismatch("bounty_claimable inconsistent with cleared & enabled"));
    }
    if sealed.cleared && sealed.ticks == 0 {
        return Err(RunProofError::PolicyMismatch("Cleared run cannot have zero ticks"));
    }
    let proof = MicroVoleithProof::from_bytes(&sealed.proof_bytes)
        .ok_or(RunProofError::BadWireFormat)?;
    let score = override_score.unwrap_or(sealed.final_score);
    let circ = flappy_run_circuit();
    let pub_io = build_slbc_pub_io(
        &sealed.dungeon_merkle_root,
        &sealed.input_tape_commit,
        &sealed.causal_vole_root,
        &sealed.bounty_app_tag,
        &sealed.winner_owner_root,
        &sealed.prover_pk_commit,
        &sealed.run_attestation_digest,
        score,
        sealed.ticks,
        sealed.crystals,
        sealed.portals,
        sealed.bounty_amount,
        sealed.cleared,
        sealed.bounty_enabled,
        sealed.bounty_claimable,
    );
    let context = encode_run_context(
        &sealed.dungeon_merkle_root,
        &sealed.input_tape_commit,
        &sealed.causal_vole_root,
        sealed.bitmap_high_water,
        &sealed.bitmap_tail,
        score,
        sealed.ticks,
        sealed.crystals,
        sealed.portals,
        sealed.cleared,
        sealed.bounty_enabled,
        sealed.bounty_claimable,
        sealed.bounty_amount,
        &sealed.winner_owner_root,
        &sealed.bounty_app_tag,
        &sealed.bounty_note_commitment,
        &sealed.prover_pk_commit,
        &sealed.run_attestation_digest,
    );
    MicroVoleithProver::verify_slab_circuit(sealed.profile, circ, &pub_io, &context, &proof)?;

    let sys = circ.word_system();
    let total_rows = sys.flat_num_rows() + pub_io.len();
    let qrom_security_bits = sealed.profile.qrom_bits(sys.word_count, total_rows);
    let rbr_bits = sealed.profile.rbr_bits(sys.word_count, total_rows);

    Ok(VerifiedRunAttestation {
        profile: sealed.profile,
        dungeon_merkle_root: sealed.dungeon_merkle_root,
        input_tape_commit: sealed.input_tape_commit,
        causal_vole_root: sealed.causal_vole_root,
        bounty_app_tag: sealed.bounty_app_tag,
        winner_owner_root: sealed.winner_owner_root,
        prover_pk_commit: sealed.prover_pk_commit,
        run_attestation_digest: sealed.run_attestation_digest,
        final_score: score,
        ticks: sealed.ticks,
        crystals: sealed.crystals,
        portals: sealed.portals,
        cleared: sealed.cleared,
        bounty_enabled: sealed.bounty_enabled,
        bounty_claimable: sealed.bounty_claimable,
        bounty_amount: sealed.bounty_amount,
        proof_bytes_len: sealed.proof_bytes.len(),
        qrom_security_bits,
        rbr_bits,
    })
}
