//! Post-quantum `MicroVoleith` Run Proof (`dsig_slab::micro_voleith`) + `DRGPOOL5`
//! `ShieldedCoReceiptTerms` Bounty Pot binding + DevTools Score Tamper Verification.
//!
//! Proves satisfiability of a `328`-word, `303`-AND-row `WordSystem` containing:
//! - Full exact RFC 9861 12-round `Keccak-p[1600, 12]` sponge attestation binding
//!   private run witness secret to public `(dungeon_merkle_root, input_tape_commit,
//!   final_score, ticks, cleared_flag, bounty_coreceipt_app_tag, bounty_amount)`, AND
//! - 3 quadratic boolean/policy AND rows enforcing `cleared_flag in {0, 1}`,
//!   `bounty_enabled in {0, 1}`, and `bounty_claimable == cleared_flag & bounty_enabled`!

use std::sync::OnceLock;

use dreggference_wire::coreceipt_flash::ShieldedCoReceiptTerms;
use dreggference_wire::pool5::{pool5_owner_root, pool5_pk_prf};
use dsig_field::keccak::{PI_SRC, RC12, RHO, TurboShake256, round};
use dsig_field::rng::XofRng;
use dsig_slab::micro_voleith::{
    MicroVoleithError, MicroVoleithProfile, MicroVoleithProof, MicroVoleithProver,
};
use dsig_slab::word_ops::{ShiftOp, WordLin, WordSystem};

use crate::dungeon::TS256_DOMAIN;

const RATE128_LANES: usize = 21; // 168 B rate for Keccak-p[1600, 12]
const RUN_DOMAIN_LANE: u64 = 0x4644_5255_4E31_001F; // "FDRUN1" || 0x1F

/// Public statement & `DRGPOOL5` shielded bounty escrow configuration attached to a run.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BountyEscrowConfig {
    pub enabled: bool,
    /// Bounty pot in micro-DRG (`1_000_000` = `1.0 DRG`).
    pub bounty_amount: u64,
    /// Shielded creator `owner_root` (derived via `DRGPOOL5` `pool5_owner_root`).
    pub creator_owner_root: [u8; 32],
    /// Shielded winner `owner_root` receiving the bounty claim witness on clear.
    pub winner_owner_root: [u8; 32],
    /// Deterministic escrow nonce.
    pub nonce: [u8; 32],
}

impl BountyEscrowConfig {
    /// Construct a deterministic `DRGPOOL5` shielded bounty escrow for a dungeon.
    pub fn for_dungeon(dungeon_root: &[u8; 32], bounty_amount: u64, enabled: bool) -> Self {
        let creator_sk = ts256_tag(b"FLAPPY_DREGGON/CREATOR_SK/v1", dungeon_root);
        let creator_guard = ts256_tag(b"FLAPPY_DREGGON/CREATOR_GUARD/v1", dungeon_root);
        let creator_owner_root = pool5_owner_root(&pool5_pk_prf(&creator_sk), &creator_guard);

        let winner_sk = ts256_tag(b"FLAPPY_DREGGON/WINNER_SK/v1", b"default-player-passkey-prf");
        let winner_guard = ts256_tag(b"FLAPPY_DREGGON/WINNER_GUARD/v1", b"default-player-guardian");
        let winner_owner_root = pool5_owner_root(&pool5_pk_prf(&winner_sk), &winner_guard);

        let nonce = ts256_tag(b"FLAPPY_DREGGON/BOUNTY_NONCE/v1", dungeon_root);
        Self {
            enabled,
            bounty_amount,
            creator_owner_root,
            winner_owner_root,
            nonce,
        }
    }

    /// Build the canonical `DRGPOOL5` `ShieldedCoReceiptTerms` binding `(dungeon_root,
    /// bounty_amount, winner_owner_root)` into `app_tag()` (`DRGCOREC/v1`) and a `135 B` note!
    pub fn build_coreceipt(&self, dungeon_root: &[u8; 32]) -> (ShieldedCoReceiptTerms, [u8; 32], [u8; 32]) {
        let sell_mint = ts256_tag(b"FLAPPY_DREGGON/MINT/DRG/v1", b"DRGPOOL5");
        let buy_mint = ts256_tag(b"FLAPPY_DREGGON/MINT/RUN_RECEIPT/v1", b"DRGPOOL5");
        let terms = ShieldedCoReceiptTerms {
            sell_mint,
            buy_mint,
            total_sell: self.bounty_amount.max(1),
            start_min_buy: 1,
            end_min_buy: 1,
            auction_start_slot: 1_000,
            auction_end_slot: 1_000,
            expiry_slot: 10_000_000,
            min_lot: 1,
            receive_precommit: self.winner_owner_root,
            owner_root: self.creator_owner_root,
            predicate_vk_digest: flappy_run_vk_digest(),
            linked_context_digest: *dungeon_root,
            nonce: self.nonce,
        };
        debug_assert!(terms.validate().is_ok());
        let app_tag = terms.app_tag();
        let fill_secret = ts256_tag(b"FLAPPY_DREGGON/FILL_SECRET/v1", &app_tag);
        let salt_full = ts256_tag(b"FLAPPY_DREGGON/NOTE_SALT/v1", &app_tag);
        let mut salt = [0u8; 24];
        salt.copy_from_slice(&salt_full[..24]);
        let note_commitment = terms.initial_note(&fill_secret, salt).commitment();
        (terms, app_tag, note_commitment)
    }
}

/// Complete public & private inputs required to seal a Flappy DREGGon run into a
/// post-quantum `MicroVoleithProof`.
#[derive(Clone, Debug)]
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
    /// Private 32-byte prover witness anchor secret (never exposed in `pub_io` or `statement`).
    pub prover_secret: [u8; 32],
}

/// Sealed post-quantum `MicroVoleith` Run Proof + `DRGPOOL5` Shielded Bounty Claim Witness.
#[derive(Clone, Debug)]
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
    pub run_attestation_digest: [u8; 32],
    pub qrom_security_bits: f64,
    pub rbr_bits: [f64; 3],
    pub proof_bytes: Vec<u8>,
}

/// Canonical digest identifying the Flappy DREGGon `WordSystem` verifier key.
pub fn flappy_run_vk_digest() -> [u8; 32] {
    let sys = run_seal_word_system();
    let mut h = TurboShake256::new(TS256_DOMAIN);
    h.absorb(b"FLAPPY_DREGGON/VK/v1");
    h.absorb_u64(sys.word_count as u64);
    h.absorb_u64(sys.flat_num_rows() as u64);
    let mut out = [0u8; 32];
    h.squeeze(&mut out);
    out
}

/// Exact `328`-word, `303`-AND-row `WordSystem` (cached once):
/// - Words `0..325` (`300` rows): RFC 9861 12-round `Keccak-p[1600, 12]` sponge permutation
/// - Word `325`: `cleared_flag` (`0` or `1`)
/// - Word `326`: `bounty_enabled` (`0` or `1`)
/// - Word `327`: `bounty_claimable` (`cleared_flag & bounty_enabled`)
pub fn run_seal_word_system() -> &'static WordSystem {
    static SYS: OnceLock<WordSystem> = OnceLock::new();
    SYS.get_or_init(|| {
        let mut sys = WordSystem::with_capacity(328, 303, 303 * 16);
        for r in 0..12usize {
            let in_base = 25 * r;
            let out_base = 25 * (r + 1);
            let c: [WordLin; 5] = core::array::from_fn(|x| WordLin {
                terms: (0..5).map(|y| (in_base + x + 5 * y, ShiftOp::Id)).collect(),
                constant: 0,
            });
            let d: [WordLin; 5] = core::array::from_fn(|x| {
                let mut lin = c[(x + 4) % 5].clone();
                let mut rot = WordLin::zero();
                for &(w, _) in &c[(x + 1) % 5].terms {
                    rot.terms.push((w, ShiftOp::Rotr64(63)));
                }
                lin = lin.xor_with(&rot);
                lin
            });
            let b: [WordLin; 25] = core::array::from_fn(|dst| {
                let src = PI_SRC[dst];
                let x = src % 5;
                let rot_l = RHO[src];
                let shift = if rot_l == 0 {
                    ShiftOp::Id
                } else {
                    ShiftOp::Rotr64((64 - rot_l) as u8)
                };
                let base_lin = WordLin::word(in_base + src).xor_with(&d[x]);
                let mut out = WordLin::zero();
                for &(w, op) in &base_lin.terms {
                    let composed = match (op, shift) {
                        (ShiftOp::Id, s) => s,
                        (ShiftOp::Rotr64(k), ShiftOp::Id) => ShiftOp::Rotr64(k),
                        (ShiftOp::Rotr64(k1), ShiftOp::Rotr64(k2)) => {
                            ShiftOp::Rotr64(((k1 as u32 + k2 as u32) & 63) as u8)
                        }
                        _ => unreachable!(),
                    };
                    out.terms.push((w, composed));
                }
                out.xor_with(&WordLin::zero())
            });
            for y in 0..5usize {
                for x in 0..5usize {
                    let idx = x + 5 * y;
                    let idx1 = ((x + 1) % 5) + 5 * y;
                    let idx2 = ((x + 2) % 5) + 5 * y;
                    let mut lhs_a = b[idx1].clone();
                    lhs_a.constant ^= u64::MAX;
                    let lhs_b = &b[idx2];
                    let rc = if idx == 0 { RC12[r] } else { 0 };
                    let mut rhs_c = b[idx].xor_with(&WordLin::word(out_base + idx));
                    rhs_c.constant ^= rc;
                    sys.push_lin(&lhs_a, lhs_b, &rhs_c);
                }
            }
        }
        // Row 300: `cleared_flag & (cleared_flag ^ 1) == 0`
        let mut cleared_xor_1 = WordLin::word(325);
        cleared_xor_1.constant = 1;
        sys.push_lin(&WordLin::word(325), &cleared_xor_1, &WordLin::zero());

        // Row 301: `bounty_enabled & (bounty_enabled ^ 1) == 0`
        let mut bounty_xor_1 = WordLin::word(326);
        bounty_xor_1.constant = 1;
        sys.push_lin(&WordLin::word(326), &bounty_xor_1, &WordLin::zero());

        // Row 302: `(cleared_flag & bounty_enabled) ^ bounty_claimable == 0`
        sys.push_lin(&WordLin::word(325), &WordLin::word(326), &WordLin::word(327));

        sys
    })
}

fn load_le64(b: &[u8]) -> u64 {
    u64::from_le_bytes(b.try_into().unwrap())
}

fn ts256_tag(domain: &[u8], body: &[u8]) -> [u8; 32] {
    let mut h = TurboShake256::new(TS256_DOMAIN);
    h.absorb(domain);
    h.absorb(body);
    let mut out = [0u8; 32];
    h.squeeze(&mut out);
    out
}

fn pack_outcome_word(score: u32, ticks: u64) -> u64 {
    (score as u64) | ((ticks & 0xFFFF_FFFF) << 32)
}

fn pack_flags_word(cleared: bool, bounty_enabled: bool, bounty_claimable: bool, crystals: u32, portals: u32) -> u64 {
    u64::from(cleared)
        | (u64::from(bounty_claimable) << 1)
        | (u64::from(bounty_enabled) << 2)
        | (((crystals as u64) & 0xFFFF) << 8)
        | (((portals as u64) & 0xFFFF) << 24)
}

#[allow(clippy::too_many_arguments)]
fn build_pub_io(
    dungeon_root: &[u8; 32],
    input_tape_commit: &[u8; 32],
    final_score: u32,
    ticks: u64,
    crystals: u32,
    portals: u32,
    cleared: bool,
    bounty_enabled: bool,
    bounty_claimable: bool,
    bounty_app_tag: &[u8; 32],
    bounty_amount: u64,
    run_attestation_digest: &[u8; 32],
) -> Vec<(usize, u64)> {
    let mut pub_io = Vec::with_capacity(28);
    // Input state public lanes 4..25 (lanes 0..4 are private prover_secret!).
    for i in 0..4 {
        pub_io.push((4 + i, load_le64(&dungeon_root[8 * i..8 * i + 8])));
        pub_io.push((8 + i, load_le64(&input_tape_commit[8 * i..8 * i + 8])));
    }
    pub_io.push((12, pack_outcome_word(final_score, ticks)));
    pub_io.push((13, pack_flags_word(cleared, bounty_enabled, bounty_claimable, crystals, portals)));
    for i in 0..4 {
        pub_io.push((14 + i, load_le64(&bounty_app_tag[8 * i..8 * i + 8])));
    }
    pub_io.push((18, bounty_amount));
    pub_io.push((19, RUN_DOMAIN_LANE));
    pub_io.push((RATE128_LANES - 1, 0x8000_0000_0000_0000));
    for lane in RATE128_LANES..25 {
        pub_io.push((lane, 0));
    }
    // Output attestation digest lanes 300..304.
    for i in 0..4 {
        pub_io.push((25 * 12 + i, load_le64(&run_attestation_digest[8 * i..8 * i + 8])));
    }
    // Policy words 325..328.
    pub_io.push((325, u64::from(cleared)));
    pub_io.push((326, u64::from(bounty_enabled)));
    pub_io.push((327, u64::from(bounty_claimable)));
    pub_io
}

#[allow(clippy::too_many_arguments)]
fn encode_run_statement(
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
    run_attestation_digest: &[u8; 32],
) -> Vec<u8> {
    let mut out = Vec::with_capacity(320);
    out.extend_from_slice(b"FLAPPY_DREGGON/RUN_SEAL/v1");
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
    out.extend_from_slice(run_attestation_digest);
    out
}

/// Seal a Flappy DREGGon run into a real post-quantum `MicroVoleithProof` using browser
/// WebCrypto entropy (`seed32`), bound to `DRGPOOL5` `ShieldedCoReceiptTerms`.
pub fn seal_run_proof(
    profile: MicroVoleithProfile,
    input: &RunSealInput,
    seed32: [u8; 32],
) -> Result<SealedRunProof, MicroVoleithError> {
    let sys = run_seal_word_system();
    let (_terms, bounty_app_tag, bounty_note_commitment) =
        input.bounty.build_coreceipt(&input.dungeon_merkle_root);
    let bounty_enabled = input.bounty.enabled;
    let bounty_claimable = input.cleared && bounty_enabled;

    let mut st = [0u64; 25];
    for i in 0..4 {
        st[i] = load_le64(&input.prover_secret[8 * i..8 * i + 8]);
        st[4 + i] = load_le64(&input.dungeon_merkle_root[8 * i..8 * i + 8]);
        st[8 + i] = load_le64(&input.input_tape_commit[8 * i..8 * i + 8]);
    }
    st[12] = pack_outcome_word(input.final_score, input.ticks);
    st[13] = pack_flags_word(
        input.cleared,
        bounty_enabled,
        bounty_claimable,
        input.crystals,
        input.portals,
    );
    for i in 0..4 {
        st[14 + i] = load_le64(&bounty_app_tag[8 * i..8 * i + 8]);
    }
    st[18] = input.bounty.bounty_amount;
    st[19] = RUN_DOMAIN_LANE;
    st[RATE128_LANES - 1] = 0x8000_0000_0000_0000;

    let mut witness = Vec::with_capacity(328);
    witness.extend_from_slice(&st);
    for &rc in &RC12 {
        round(&mut st, rc);
        witness.extend_from_slice(&st);
    }
    witness.push(u64::from(input.cleared));
    witness.push(u64::from(bounty_enabled));
    witness.push(u64::from(bounty_claimable));

    let mut run_attestation_digest = [0u8; 32];
    for i in 0..4 {
        run_attestation_digest[8 * i..8 * i + 8].copy_from_slice(&st[i].to_le_bytes());
    }

    let pub_io = build_pub_io(
        &input.dungeon_merkle_root,
        &input.input_tape_commit,
        input.final_score,
        input.ticks,
        input.crystals,
        input.portals,
        input.cleared,
        bounty_enabled,
        bounty_claimable,
        &bounty_app_tag,
        input.bounty.bounty_amount,
        &run_attestation_digest,
    );
    let statement = encode_run_statement(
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
        &bounty_app_tag,
        &bounty_note_commitment,
        &run_attestation_digest,
    );

    let mut rng = XofRng::from_seed(seed32);
    let proof = MicroVoleithProver::prove_word_system_with_rng(
        profile, sys, &pub_io, &witness, &statement, &mut rng,
    )?;
    let proof_bytes = proof.to_bytes();

    let total_rows = sys.flat_num_rows() + pub_io.len();
    let qrom_security_bits = profile.qrom_bits(sys.word_count, total_rows);
    let rbr_bits = profile.rbr_bits(sys.word_count, total_rows);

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
        bounty_app_tag,
        bounty_note_commitment,
        run_attestation_digest,
        qrom_security_bits,
        rbr_bits,
        proof_bytes,
    })
}

/// Verify a `SealedRunProof` via the real `MicroVoleithProver::verify_word_system` verifier,
/// optionally substituting `override_score` (e.g. `Some(9999)` for the live DevTools Tamper Test!).
pub fn verify_sealed_run_proof(
    sealed: &SealedRunProof,
    override_score: Option<u32>,
) -> Result<(), MicroVoleithError> {
    let proof = MicroVoleithProof::from_bytes(&sealed.proof_bytes)
        .ok_or(MicroVoleithError::BadWireFormat)?;
    let score = override_score.unwrap_or(sealed.final_score);
    let sys = run_seal_word_system();
    let pub_io = build_pub_io(
        &sealed.dungeon_merkle_root,
        &sealed.input_tape_commit,
        score,
        sealed.ticks,
        sealed.crystals,
        sealed.portals,
        sealed.cleared,
        sealed.bounty_enabled,
        sealed.bounty_claimable,
        &sealed.bounty_app_tag,
        sealed.bounty_amount,
        &sealed.run_attestation_digest,
    );
    let statement = encode_run_statement(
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
        &sealed.run_attestation_digest,
    );
    MicroVoleithProver::verify_word_system(sealed.profile, sys, &pub_io, &statement, &proof)
}
