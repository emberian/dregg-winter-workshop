// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Zero-allocator `#![no_std]` RFC 9861 `TurboSHAKE256` (`Keccak-p[1600, 12]`, rate 136 bytes),
//! rejection-sampled finite-field XOF streams, binary Merkle verification, `Transcript`, and `XofRng`,
//! re-exported directly from the single authoritative `dsig-field` (`dsig-v2`).

pub use dsig_field::keccak::{
    keccak_p12, keccak_p12_x4_portable, keccak_p12_x4_transposed, turboshake128, turboshake256,
    FieldStream, Sponge, State, TurboShake256, DOMAIN_RNG, DOMAIN_TRANSCRIPT, RATE, RATE_128,
    RC12,
};
#[cfg(target_arch = "x86_64")]
pub use dsig_field::keccak::keccak_p12_x4_avx2_transposed;
pub use dsig_field::rng::XofRng;
pub use dsig_field::Transcript;

/// Short alias matching `dark_pouw::xof::Ts`.
pub type Ts = TurboShake256;

/// 32-byte digest used across `hfhss` and `dreggference` wire schemas.
pub type Digest = [u8; 32];

/// Domain-separation bytes shared across `hfhss` and `dreggference` (`0x01..=0x7F`, RFC 9861).
pub mod ds {
    // Dark-PoUW (`hfhss::dark_pouw::xof::ds`)
    pub const LEAF: u8 = 0x10;
    pub const NODE: u8 = 0x11;
    pub const NOISE: u8 = 0x12;
    pub const TICKET: u8 = 0x13;
    pub const FREIVALDS: u8 = 0x14;
    pub const KEYGEN: u8 = 0x15;
    pub const SEED: u8 = 0x17;
    pub const TICKET_NH: u8 = 0x18;
    pub const RANDOMIZER: u8 = 0x19;
    // Custody & transcripts
    pub const GGM_PRG: u8 = 0x1A;
    pub const BATCH: u8 = 0x1B;
    pub const DOMAIN_TRANSCRIPT: u8 = 0x1C;
    pub const DOMAIN_RNG: u8 = 0x1D;
    pub const MAC_KEY: u8 = 0x1E;
    pub const ZERO: u8 = 0x21;
    pub const CHALLENGE: u8 = 0x22;
    pub const COMMIT: u8 = 0x23;
    pub const REFRESH: u8 = 0x24;
}

#[cfg(feature = "count-perms")]
static PERM_BASELINE: core::sync::atomic::AtomicU64 = core::sync::atomic::AtomicU64::new(0);

#[cfg(feature = "count-perms")]
#[inline(always)]
pub fn keccak_perm_count() -> u64 {
    let raw = dsig_field::opcount::snapshot()[dsig_field::opcount::Op::Permutation12 as usize];
    raw.saturating_sub(PERM_BASELINE.load(core::sync::atomic::Ordering::Relaxed))
}

#[cfg(feature = "count-perms")]
#[inline(always)]
pub fn reset_keccak_perm_count() {
    let raw = dsig_field::opcount::snapshot()[dsig_field::opcount::Op::Permutation12 as usize];
    PERM_BASELINE.store(raw, core::sync::atomic::Ordering::Relaxed);
}

#[inline]
pub fn ticket_value(d: &Digest) -> u64 {
    u64::from_le_bytes(d[..8].try_into().unwrap())
}

#[inline]
pub fn node_hash(l: &Digest, r: &Digest) -> Digest {
    let mut h = TurboShake256::new(ds::NODE);
    h.absorb(l).absorb(r);
    h.digest32()
}

/// Verify a binary Merkle path with explicit leaf-count depth binding (`hfhss` semantics).
pub fn merkle_verify_exact(
    root: &Digest,
    leaf: Digest,
    mut idx: usize,
    path: &[Digest],
    leaves: usize,
) -> bool {
    if leaves == 0
        || idx >= leaves
        || path.len() != (usize::BITS - (leaves - 1).leading_zeros()) as usize
    {
        return false;
    }
    let mut acc = leaf;
    for sib in path {
        acc = if idx & 1 == 0 {
            node_hash(&acc, sib)
        } else {
            node_hash(sib, &acc)
        };
        idx >>= 1;
    }
    idx == 0 && &acc == root
}

/// Verify a binary Merkle path without a separate `leaves` count (checks `idx == 0` after folding).
pub fn merkle_verify(root: &Digest, leaf: Digest, mut idx: usize, path: &[Digest]) -> bool {
    let mut acc = leaf;
    for sib in path {
        acc = if idx & 1 == 0 {
            node_hash(&acc, sib)
        } else {
            node_hash(sib, &acc)
        };
        idx >>= 1;
    }
    idx == 0 && &acc == root
}
