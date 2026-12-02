//! Treasury wire format. All integer fields use little endian.
use qsag_accel::sha2::sha256_tagged;
use qsag_core::{
    belt_latch::BELT_LATCH_MAX_STATE_BYTES,
    poseidon2_mpc::{HEM_JORTS_PK_BYTES, HEM_JORTS_SIG_BYTES},
};
use qsag_fts::{COMPACT1122_CURSOR_BYTES, COMPACT1122_SIG_BYTES};

pub const VAULT_SEED: &[u8] = b"pq-treasury";
pub const STAGE_SEED: &[u8] = b"pq-stage";
pub const INIT_PQ_TREASURY: u8 = 0;
pub const OPEN_PQ_STAGE: u8 = 1;
pub const STAGE_PQ_PAYLOAD_CHUNK: u8 = 2;
pub const VERIFY_AND_AUTHORIZE_SPEND: u8 = 3;
pub const CLOSE_PQ_STAGE: u8 = 4;
pub const MAX_CHUNK: usize = 960;

// Treasury: discriminator | migration domain | canonical committee key | latch length | latch.
pub const VAULT_MAGIC: &[u8; 8] = b"PQVAULT1";
pub const DOMAIN: usize = 8;
pub const COMMITTEE: usize = DOMAIN + 32;
pub const LATCH_LEN: usize = COMMITTEE + HEM_JORTS_PK_BYTES;
pub const LATCH: usize = LATCH_LEN + 2;
pub const VAULT_BYTES: usize = LATCH + BELT_LATCH_MAX_STATE_BYTES;

// Stage: discriminator | vault | rent payer | recipient | phase | length | digest | cursor | payload.
pub const STAGE_MAGIC: &[u8; 8] = b"PQSTAGE1";
pub const VAULT: usize = 8;
pub const WRITER: usize = VAULT + 32;
pub const RECIPIENT: usize = WRITER + 32;
pub const PHASE: usize = RECIPIENT + 32;
pub const WRITTEN: usize = PHASE + 1;
pub const DIGEST: usize = WRITTEN + 2;
pub const CURSOR: usize = DIGEST + 32;
pub const PAYLOAD: usize = CURSOR + COMPACT1122_CURSOR_BYTES;
pub const JORTS: usize = 72; // amount | compact seed | compact root
pub const COMPACT: usize = JORTS + HEM_JORTS_SIG_BYTES;
pub const PAYLOAD_BYTES: usize = COMPACT + COMPACT1122_SIG_BYTES;
pub const STAGE_BYTES: usize = PAYLOAD + PAYLOAD_BYTES;

pub const WRITING: u8 = 0;
pub const JORTS_INIT: u8 = 1;
pub const JORTS_STEP: u8 = 2;
pub const COMPACT_INIT: u8 = 3;
pub const COMPACT_STEP: u8 = 4;
pub const SETTLE: u8 = 5;

pub const ERR_FROZEN: u32 = 1;
pub const ERR_LEAF: u32 = 2;
pub const ERR_JORTS: u32 = 3;
pub const ERR_COMPACT: u32 = 4;

pub fn migration_domain(genesis: &[u8; 32], program: &[u8; 32], vault: &[u8; 32]) -> [u8; 32] {
    let mut frame = [0; 96];
    frame[..32].copy_from_slice(genesis);
    frame[32..64].copy_from_slice(program);
    frame[64..].copy_from_slice(vault);
    sha256_tagged(b"Solana treasury migration v1", &frame)
}

/// Same signing transcript as the host migration example. The 72-byte prefix carries
/// amount (LE), Compact1122 seed and Compact1122 root, in that order.
pub fn spend_digest(
    domain: &[u8; 32],
    vault: &[u8; 32],
    committee: &[u8; HEM_JORTS_PK_BYTES],
    recipient: &[u8; 32],
    leaf: u32,
    prefix: &[u8; JORTS],
) -> [u8; 32] {
    let mut frame = [0; 32 + 32 + HEM_JORTS_PK_BYTES + 32 + 8 + 4 + 64];
    let mut out = &mut frame[..];
    for item in [
        domain.as_slice(),
        vault,
        committee,
        recipient,
        &prefix[..8],
        &leaf.to_le_bytes(),
        &prefix[8..],
    ] {
        let (field, rest) = out.split_at_mut(item.len());
        field.copy_from_slice(item);
        out = rest;
    }
    sha256_tagged(b"Solana treasury spend v1", &frame)
}
