//! Native SOL application of the depth-16 row statement. Distinct pool
//! domain, native lamports and independent nullifier registry. Neither
//! an EVM root nor an observation of an EVM spend funds this ledger.
use crate::{keccak::Keccak256Oracle, row_stage::STATEMENT};
use core::ops::Range;

pub const DEPOSIT: u8 = 25;
pub const SPEND: u8 = 26;
pub const POOL: &[u8; 8] = b"JSP2SOL1";
pub const RECORD: &[u8; 8] = b"JSP2LOG1";
pub const SPENT: &[u8; 8] = b"JSP2NUL1";
pub const SCOPE: usize = 8;
pub const TIER: usize = 40;
pub const COUNT: usize = 48;
pub const BALANCE: usize = 56;
pub const FRONTIER: usize = 64;
pub const POOL_LEN: usize = FRONTIER + 16 * 3 * 32;
// A capsule record holds one leaf and one opaque recovery capsule.
// Only the leaf is appended to the frontier.
pub const ROOT: usize = 40;
pub const FIRST: usize = 72;
pub const LEAVES: usize = 80;
pub const DEPOSIT_LEN: usize = LEAVES + 32;
pub const CAPSULE_LEN: usize = DEPOSIT_LEN + 32;
pub const SPEND_LEN: usize = LEAVES + 96;

/// Number of actual leaf bytes, excluding the optional capsule.
pub fn leaf_bytes(record_len: usize) -> Option<usize> {
    match record_len {
        DEPOSIT_LEN | CAPSULE_LEN => Some(32),
        SPEND_LEN => Some(96),
        _ => None,
    }
}
pub const VK: [u8; 32] = [
    0xa3, 0x0f, 0x0a, 0x2d, 0x62, 0x98, 0x37, 0x2e, 0x6d, 0x37, 0x0c, 0x77, 0xb5, 0x46, 0x78, 0x39,
    0x1a, 0x38, 0x31, 0x65, 0xcd, 0x56, 0x71, 0xa3, 0xb1, 0xaa, 0xd5, 0x9a, 0x41, 0xbb, 0x0c, 0x4f,
];
pub const CIRCUIT: [u8; 50] = [
    0x90, 0x2c, 0x30, 0x46, 0xa3, 0xbf, 0x50, 0x1b, 0x76, 0x71, 0xf7, 0x68, 0xd4, 0x6a, 0x85, 0x3b,
    0x00, 0xdc, 0xda, 0xe8, 0xfd, 0x59, 0xda, 0x6c, 0x7d, 0x36, 0xff, 0xce, 0x08, 0x8d, 0x9a, 0x8c,
    0xf4, 0x6c, 0x11, 0x17, 0x75, 0x05, 0xbf, 0x28, 0xdd, 0x78, 0xa7, 0x3c, 0x64, 0xa5, 0xa4, 0xda,
    0x64, 0x24,
];

/// The slab statement (dsig-slab `LoadedSlabCircuit::statement_bytes`, Lean
/// `Dsig.Verifier.SlabStatement.statementWords`) is whole little-endian words:
/// the tag padded to five words, the circuit digest as seven words, the
/// count 44, the 44 public words, the context's byte count 64, the context
/// (VK, then the spend digest). Public word `i` is statement word `13 + i`.
pub const PUBLIC: Range<usize> = 104..456;
/// Where the spend digest, the context's second half, starts.
pub const DIGEST_AT: usize = 496;
/// The bytes before the public words: tag, circuit digest, count.
pub const HEAD: [u8; 104] = head();
/// The bytes between the public words and the spend digest: the context's
/// byte count, then the VK.
pub const MID: [u8; 40] = mid();

const fn head() -> [u8; 104] {
    let tag = b"dsig-slab/slab-circuit/statement/v2";
    let mut h = [0; 104];
    let mut i = 0;
    while i < tag.len() {
        h[i] = tag[i];
        i += 1;
    }
    i = 0;
    while i < CIRCUIT.len() {
        h[40 + i] = CIRCUIT[i];
        i += 1;
    }
    h[96] = 44;
    h
}

const fn mid() -> [u8; 40] {
    let mut m = [0; 40];
    m[0] = 64;
    let mut i = 0;
    while i < VK.len() {
        m[8 + i] = VK[i];
        i += 1;
    }
    m
}

/// Reconstruct the exact transcript statement from the browser's public
/// fields and spend digest. The verifier checks the digest again on SBF.
pub fn statement(public: &[u8; 352], digest: &[u8; 32]) -> [u8; STATEMENT] {
    let mut s = [0; STATEMENT];
    s[..PUBLIC.start].copy_from_slice(&HEAD);
    s[PUBLIC].copy_from_slice(public);
    s[PUBLIC.end..DIGEST_AT].copy_from_slice(&MID);
    s[DIGEST_AT..].copy_from_slice(digest);
    s
}
pub fn scope(
    h: &impl Keccak256Oracle,
    program: &[u8; 32],
    genesis: &[u8; 32],
    pool: &[u8; 32],
) -> [u8; 32] {
    h.keccak256_slices(&[b"DRGPOOL5/SCOPE/v1", program, genesis, pool])
}
pub fn deposit_leaf(
    h: &impl Keccak256Oracle,
    amount: u64,
    owner: &[u8; 32],
    salt: &[u8; 24],
) -> [u8; 32] {
    h.keccak256_slices(&[
        b"DRGPN5K",
        &[0; 32],
        &(amount as u128).to_be_bytes(),
        owner,
        &[0; 32],
        salt,
    ])
}

/// The verified output must open to this specific zero-valued native
/// note to omit it. Never elide an arbitrary commitment on a caller hint.
/// The two nullifiers and zero-based slot make each padding note distinct.
pub fn padding(h: &impl Keccak256Oracle, io: &[u8], slot: u8) -> [u8; 32] {
    let owner = h.keccak256_slices(&[b"ROWPAD02", &io[..32], &io[64..128], &[slot]]);
    deposit_leaf(h, 0, &owner, &[0; 24])
}

pub fn padded_from(h: &impl Keccak256Oracle, io: &[u8], first: u8) -> bool {
    first < 3
        && io.len() == 352
        && (first..3).all(|slot| {
            let i = 128 + usize::from(slot) * 32;
            io[i..i + 32] == padding(h, io, slot)
        })
}

/// Disjoint from a plain payout, which must match the memo's low 20 bytes.
pub fn send_memo(
    h: &impl Keccak256Oracle,
    destination: &[u8; 32],
    capsule: &[u8; 32],
) -> Option<[u8; 32]> {
    let memo = h.keccak256_slices(&[b"ROWSEND2", destination, capsule]);
    (memo[12..] != destination[12..]).then_some(memo)
}
/// Base-four frontier. Save only completed siblings to the left of
/// the next leaf. The other children are the level's empty subtree.
pub fn append(h: &impl Keccak256Oracle, pool: &mut [u8], mut node: [u8; 32]) -> Option<[u8; 32]> {
    let count = u64::from_le_bytes(pool[COUNT..COUNT + 8].try_into().ok()?);
    if count >= 1 << 32 {
        return None;
    }
    let mut empty = [0; 32];
    for level in 0..16 {
        let pos = ((count >> (2 * level)) & 3) as usize;
        let frontier = &mut pool[FRONTIER + level * 96..][..96];
        let mut children = [empty; 4];
        children.as_flattened_mut()[..32 * pos].copy_from_slice(&frontier[..32 * pos]);
        children[pos] = node;
        if pos != 3 {
            frontier[32 * pos..][..32].copy_from_slice(&node);
        }
        node = h.keccak256_slices(&[b"DRGQN5K", children.as_flattened()]);
        empty = h.keccak256_slices(&[b"DRGQN5K", &empty, &empty, &empty, &empty]);
    }
    pool[COUNT..COUNT + 8].copy_from_slice(&(count + 1).to_le_bytes());
    Some(node)
}

/// A quote routes a public withdrawal through a deterministic system PDA.
/// Only its three-way distribution is authorized. The two named recipients
/// are fixed before proving. The remaining amount rewards the closing payer.
pub const SPLIT_FEE: u8 = 28;
pub const FEE: &[u8; 8] = b"ROWFEE01";
pub use crate::row_service::fee_shares;

/// A fee-paying cash exit authorizes a complete 32-byte beneficiary, underwriting
/// pair and fee schedule. The gross withdrawal is already in the statement.
/// Reject the legacy encoding so an ordinary spend cannot bypass distribution.
pub fn exit_memo(
    h: &impl Keccak256Oracle,
    program: &[u8; 32],
    recipient: &[u8; 32],
    sponsor: &[u8; 32],
    writer: &[u8; 32],
    quote: &[u8; 12],
) -> Option<[u8; 32]> {
    let memo = h.keccak256_slices(&[b"ROWEXIT1", program, recipient, sponsor, writer, quote]);
    (recipient != &[0; 32] && memo[12..] != recipient[12..]).then_some(memo)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::keccak::HostKeccak256 as H;

    #[test]
    fn only_native_padding_at_the_proved_slot_is_elidable() {
        let mut io = [0u8; 352];
        io[64] = 1;
        for slot in 0..3 {
            let pad = padding(&H, &io, slot);
            let i = 128 + usize::from(slot) * 32;
            io[i..i + 32].copy_from_slice(&pad);
        }
        assert!(padded_from(&H, &io, 0));
        for slot in 0..3 {
            let mut changed = io;
            let i = 128 + slot * 32;
            changed[i..i + 32].copy_from_slice(&deposit_leaf(&H, 1, &[1; 32], &[0; 24]));
            assert!(!padded_from(&H, &changed, 0));
            assert_eq!(padded_from(&H, &changed, 1), slot == 0);
        }
        for offset in [0, 64, 96, 160, 192] {
            let mut changed = io;
            changed[offset] ^= 1;
            assert!(!padded_from(&H, &changed, 1));
        }
    }
}
