//! Native SOL application of the depth-16 row statement. Distinct pool
//! domain, native lamports and independent nullifier registry. Neither
//! an EVM root nor an observation of an EVM spend funds this ledger.
use crate::{keccak::Keccak256Oracle, row_stage::STATEMENT};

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
// Each published record commits one deposit or the three spend outputs.
pub const ROOT: usize = 40;
pub const FIRST: usize = 72;
pub const LEAVES: usize = 80;
pub const DEPOSIT_LEN: usize = LEAVES + 32;
pub const SPEND_LEN: usize = LEAVES + 96;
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

/// Reconstruct the exact transcript statement from the browser's public
/// fields and spend digest. The verifier checks the digest again on SBF.
pub fn statement(public: &[u8; 352], digest: &[u8; 32]) -> [u8; STATEMENT] {
    let mut s = [0; STATEMENT];
    s[..35].copy_from_slice(b"dsig-slab/slab-circuit/statement/v1");
    s[35..85].copy_from_slice(&CIRCUIT);
    s[85..89].copy_from_slice(&44u32.to_le_bytes());
    s[89..441].copy_from_slice(public);
    s[441..445].copy_from_slice(&64u32.to_le_bytes());
    s[445..477].copy_from_slice(&VK);
    s[477..].copy_from_slice(digest);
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
