// SPDX-License-Identifier: AGPL-3.0-or-later
//! Association roots of a `DRGPOOL5` pool on chain, and the on-chain check of a `Pool5JoinSplit`'s
//! two association proofs against them.
//!
//! A JoinSplit's statement carries one `DRGLINK/BUS/v1` link commitment per input
//! (`poi_link_commit0`, `poi_link_commit1`). An association proof
//! (`PanZk.Authmesh.Pool5JoinSplitAndPoi.pool5AssociationProofCircuit`, mode `Both`) shows that the
//! input behind a link is a deposit in a clean association set and outside the sorted gaps of a
//! bad-deposit set, given the two set roots.
//!
//! * [`ix::PUBLISH_POOL5_ASSOCIATION_ROOTS`] (`120`): a publisher appends `(clean_root,
//!   bad_gap_root)` to its own [`Pool5AssociationRoots`] account of a pool,
//!   `[SEED_POOL5_ASSOCIATION, pool_id, publisher]`, created on first use. The account keeps the
//!   last [`ASSOCIATION_ROOT_RING`] pairs, so proofs made against a recent pair stay valid. Only the
//!   publisher whose key is in the address writes it. With [`PUBLISH_REVOKE_EARLIER`] the account
//!   keeps only the new pair, so receipts against earlier roots stop verifying: this is how a
//!   publisher's sanction takes effect at once.
//! * [`ix::VERIFY_POOL5_ASSOCIATION`] (`121`): consumes a verified stage of the pool's verifier
//!   holding a batch of two association proofs, one per link, under the association key the pool
//!   pinned at initialisation (`Pool5State::association_vk_digest`), for the pool's own scope and a
//!   root pair the publisher's account holds ([`association_statements_root`]). The two links must be those of an
//!   `EXECUTE_POOL5_JOINSPLIT` (`103`) of the same program and pool in the same transaction, so
//!   the receipt answers for that transfer's inputs and no other. The program logs
//!   [`ASSOCIATION_EVENT_TAG`] with the publisher, the roots and the links.
//!
//! The key a pool pins is [`pool5_association_sbf_vk`]: the Lean `WPRG`
//! `PanZk.Pool.Pool5JoinSplitAndPoi.pool5AssociationProofWprg d`, the association circuit with
//! its Keccak bank unrolled into flat rows (`pool5AssociationProofFlat_sound`), emitted by
//! `lake exe pool5-emit` into `artifacts/pool5_association_d{2,6}.wprg.gz`.
//!
//! Which publisher a reader accepts is the reader's choice: the event names it, and its roots are
//! public on chain. The circuit key is fixed by the pool; a publisher chooses sets, never the
//! circuit that checks membership in them. The pinned key fixes the depth of the association
//! trees, so every publisher of a pool keeps its sets at that depth.

use crate::anon_pool::keccak256_hash;
use crate::pool5_joinsplit::{ExecutePool5JoinSplitArgs, POOL5_POI_BUS_SCHEMA_V1, POOL5_POI_PUB_WORDS};

pub mod ix {
    pub const PUBLISH_POOL5_ASSOCIATION_ROOTS: u8 = 120;
    pub const VERIFY_POOL5_ASSOCIATION: u8 = 121;
}

/// `[SEED_POOL5_ASSOCIATION, pool_id, publisher]`.
pub const SEED_POOL5_ASSOCIATION: &[u8] = b"drgpool5_assoc";
pub const POOL5_ASSOCIATION_DISC: [u8; 8] = *b"DRGP5AS1";
/// Root pairs a publisher's account keeps.
pub const ASSOCIATION_ROOT_RING: usize = 16;
/// `PUBLISH_POOL5_ASSOCIATION_ROOTS` flag: forget every earlier pair.
pub const PUBLISH_REVOKE_EARLIER: u8 = 1;
/// `sol_log_data` tag of a verified association: `tag || publisher || clean_root || bad_gap_root
/// || poi_link_commit0 || poi_link_commit1`.
pub const ASSOCIATION_EVENT_TAG: &[u8] = b"DRGP5AS1/VERIFIED";
/// `mode` word of an association statement: clean inclusion and bad-gap exclusion together.
pub const POI_MODE_BOTH: u64 = 2;
/// Verifier public-I/O bytes of one association statement: `count_le16 || (idx_le16 || val_le64) * 18`.
pub const POOL5_POI_PUB_IO_BYTES: usize = 2 + 10 * POOL5_POI_PUB_WORDS;

/// Lean-emitted `pool5AssociationProofWprg 2` (`WPRG` v1, `18` public words), gzip-compressed.
#[cfg(feature = "std")]
pub static POOL5_ASSOCIATION_D2_WPRG_GZ: &[u8] = include_bytes!("../artifacts/pool5_association_d2.wprg.gz");

/// Lean-emitted `pool5AssociationProofWprg 6`, gzip-compressed.
#[cfg(feature = "std")]
pub static POOL5_ASSOCIATION_D6_WPRG_GZ: &[u8] = include_bytes!("../artifacts/pool5_association_d6.wprg.gz");

#[cfg(feature = "std")]
static POOL5_ASSOCIATION_VK: [std::sync::OnceLock<(Vec<u8>, [u8; 32])>; 2] =
    [std::sync::OnceLock::new(), std::sync::OnceLock::new()];

/// The association circuit at `depth` (2 or 6) as a key of the `dsig_solana_sbf` verifier:
/// `(vk_payload, native digest)`. A pool pins the digest at initialisation
/// (`InitPool5Args::association_vk_digest`); the verifier account holds the payload.
#[cfg(feature = "std")]
pub fn pool5_association_sbf_vk(depth: usize) -> Option<(&'static [u8], [u8; 32])> {
    use dsig_solana_wire::keccak::{sbf_vk_digest, HostKeccak256, SBF_VK_SINGLE_HASH_LIMIT};
    let (slot, gz) = match depth {
        2 => (0, POOL5_ASSOCIATION_D2_WPRG_GZ),
        6 => (1, POOL5_ASSOCIATION_D6_WPRG_GZ),
        _ => return None,
    };
    let (payload, pinned) = POOL5_ASSOCIATION_VK[slot].get_or_init(|| {
        dsig_solana_wire::prover::encode_vk_payload(&crate::pool5_joinsplit::inflate_gz(gz, 2_000_000), &[], &[])
    });
    let digest = if payload.len() > SBF_VK_SINGLE_HASH_LIMIT {
        sbf_vk_digest(&HostKeccak256, payload)
    } else {
        *pinned
    };
    Some((payload.as_slice(), digest))
}

pub mod accounts {
    pub const PUBLISH_LEN: usize = 4;
    pub const PUBLISH_PUBLISHER: usize = 0;
    pub const PUBLISH_POOL5: usize = 1;
    pub const PUBLISH_ROOTS: usize = 2;
    pub const PUBLISH_SYSTEM: usize = 3;

    pub const VERIFY_LEN: usize = 6;
    pub const VERIFY_WRITER: usize = 0;
    pub const VERIFY_ZK_STAGE: usize = 1;
    pub const VERIFY_POOL5: usize = 2;
    pub const VERIFY_ROOTS: usize = 3;
    pub const VERIFY_ZK_VERIFIER: usize = 4;
    pub const VERIFY_INSTRUCTIONS: usize = 5;
}

fn rd32(b: &[u8], at: usize) -> [u8; 32] {
    let mut o = [0u8; 32];
    o.copy_from_slice(&b[at..at + 32]);
    o
}

/// The `DRGP5AS1` account of one publisher for one pool.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pool5AssociationRoots {
    pub pool_id: [u8; 32],
    pub publisher: [u8; 32],
    /// Pairs published so far; the newest is at `(seq - 1) % ASSOCIATION_ROOT_RING`.
    pub seq: u64,
    /// `(clean_root, bad_gap_root)` pairs; unused slots are zero.
    pub ring: [([u8; 32], [u8; 32]); ASSOCIATION_ROOT_RING],
    pub bump: u8,
}

impl Pool5AssociationRoots {
    pub const LEN: usize = 8 + 32 + 32 + 8 + 64 * ASSOCIATION_ROOT_RING + 1;

    pub fn new(pool_id: [u8; 32], publisher: [u8; 32], bump: u8) -> Self {
        Self { pool_id, publisher, seq: 0, ring: [([0u8; 32], [0u8; 32]); ASSOCIATION_ROOT_RING], bump }
    }

    /// Append a pair, overwriting the oldest once the ring is full. A zero root is refused: the
    /// association circuit's trees never have one, and unused slots are zero.
    pub fn publish(&mut self, clean_root: [u8; 32], bad_gap_root: [u8; 32]) -> Option<()> {
        if clean_root == [0u8; 32] || bad_gap_root == [0u8; 32] {
            return None;
        }
        let slot = (self.seq % ASSOCIATION_ROOT_RING as u64) as usize;
        self.ring[slot] = (clean_root, bad_gap_root);
        self.seq = self.seq.checked_add(1)?;
        Some(())
    }

    /// Whether `(clean_root, bad_gap_root)` is one of the pairs the ring holds.
    pub fn holds(&self, clean_root: &[u8; 32], bad_gap_root: &[u8; 32]) -> bool {
        *clean_root != [0u8; 32] && self.ring.iter().any(|(c, b)| c == clean_root && b == bad_gap_root)
    }

    /// Forget every pair published so far; `seq` keeps counting.
    pub fn revoke_earlier(&mut self) {
        self.ring = [([0u8; 32], [0u8; 32]); ASSOCIATION_ROOT_RING];
    }

    /// Whether the ring holds the latest pair and nothing else.
    pub fn only_latest(&self) -> bool {
        let Some(n) = self.seq.checked_sub(1) else { return false };
        let latest = (n % ASSOCIATION_ROOT_RING as u64) as usize;
        self.ring.iter().enumerate().all(|(i, pair)| i == latest || *pair == ([0u8; 32], [0u8; 32]))
    }

    /// The most recent pair, if any was published.
    pub fn latest(&self) -> Option<([u8; 32], [u8; 32])> {
        let n = self.seq.checked_sub(1)?;
        Some(self.ring[(n % ASSOCIATION_ROOT_RING as u64) as usize])
    }

    pub fn pack(&self, dst: &mut [u8]) -> Option<()> {
        let d = dst.get_mut(..Self::LEN)?;
        d[..8].copy_from_slice(&POOL5_ASSOCIATION_DISC);
        d[8..40].copy_from_slice(&self.pool_id);
        d[40..72].copy_from_slice(&self.publisher);
        d[72..80].copy_from_slice(&self.seq.to_le_bytes());
        let mut at = 80;
        for (c, b) in &self.ring {
            d[at..at + 32].copy_from_slice(c);
            d[at + 32..at + 64].copy_from_slice(b);
            at += 64;
        }
        d[at] = self.bump;
        Some(())
    }

    pub fn unpack(src: &[u8]) -> Option<Self> {
        if src.len() != Self::LEN || src[..8] != POOL5_ASSOCIATION_DISC {
            return None;
        }
        let mut ring = [([0u8; 32], [0u8; 32]); ASSOCIATION_ROOT_RING];
        let mut at = 80;
        for slot in ring.iter_mut() {
            *slot = (rd32(src, at), rd32(src, at + 32));
            at += 64;
        }
        Some(Self {
            pool_id: rd32(src, 8),
            publisher: rd32(src, 40),
            seq: u64::from_le_bytes(src[72..80].try_into().ok()?),
            ring,
            bump: src[at],
        })
    }
}

/// `PUBLISH_POOL5_ASSOCIATION_ROOTS` body: `clean_root || bad_gap_root || flags`, flags `0` or
/// [`PUBLISH_REVOKE_EARLIER`].
pub fn encode_publish(clean_root: &[u8; 32], bad_gap_root: &[u8; 32], revoke_earlier: bool) -> [u8; 66] {
    let mut o = [0u8; 66];
    o[0] = ix::PUBLISH_POOL5_ASSOCIATION_ROOTS;
    o[1..33].copy_from_slice(clean_root);
    o[33..65].copy_from_slice(bad_gap_root);
    o[65] = if revoke_earlier { PUBLISH_REVOKE_EARLIER } else { 0 };
    o
}

/// `(clean_root, bad_gap_root, revoke_earlier)`.
pub fn decode_publish(body: &[u8]) -> Option<([u8; 32], [u8; 32], bool)> {
    if body.len() != 65 || body[64] > PUBLISH_REVOKE_EARLIER {
        return None;
    }
    Some((rd32(body, 0), rd32(body, 32), body[64] == PUBLISH_REVOKE_EARLIER))
}

/// `VERIFY_POOL5_ASSOCIATION` arguments. The circuit key is the pool's, so it is not an argument.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VerifyAssociationArgs {
    pub clean_root: [u8; 32],
    pub bad_gap_root: [u8; 32],
    /// The JoinSplit's `poi_link_commit0`, `poi_link_commit1`.
    pub links: [[u8; 32]; 2],
}

impl VerifyAssociationArgs {
    pub const BODY_LEN: usize = 32 * 4;

    pub fn encode(&self) -> [u8; 1 + Self::BODY_LEN] {
        let mut o = [0u8; 1 + Self::BODY_LEN];
        o[0] = ix::VERIFY_POOL5_ASSOCIATION;
        for (k, f) in [&self.clean_root, &self.bad_gap_root, &self.links[0], &self.links[1]]
            .into_iter()
            .enumerate()
        {
            o[1 + 32 * k..33 + 32 * k].copy_from_slice(f);
        }
        o
    }

    pub fn decode(body: &[u8]) -> Option<Self> {
        if body.len() != Self::BODY_LEN {
            return None;
        }
        Some(Self {
            clean_root: rd32(body, 0),
            bad_gap_root: rd32(body, 32),
            links: [rd32(body, 64), rd32(body, 96)],
        })
    }
}

/// Public words of one association statement in mode `Both`, matching
/// `Pool5PoiPubWires.toPubIo`: `pool_scope(4) || bus_schema || link(4) || clean_root(4) ||
/// bad_gap_root(4) || mode`.
pub fn association_public_words(
    pool_scope: &[u8; 32],
    link: &[u8; 32],
    clean_root: &[u8; 32],
    bad_gap_root: &[u8; 32],
) -> [u64; POOL5_POI_PUB_WORDS] {
    let w = |b: &[u8; 32], i: usize| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().unwrap());
    let mut out = [0u64; POOL5_POI_PUB_WORDS];
    for i in 0..4 {
        out[i] = w(pool_scope, i);
        out[5 + i] = w(link, i);
        out[9 + i] = w(clean_root, i);
        out[13 + i] = w(bad_gap_root, i);
    }
    out[4] = POOL5_POI_BUS_SCHEMA_V1;
    out[17] = POI_MODE_BOTH;
    out
}

fn public_io(words: &[u64; POOL5_POI_PUB_WORDS]) -> [u8; POOL5_POI_PUB_IO_BYTES] {
    let mut out = [0u8; POOL5_POI_PUB_IO_BYTES];
    out[0..2].copy_from_slice(&(POOL5_POI_PUB_WORDS as u16).to_le_bytes());
    for (i, v) in words.iter().enumerate() {
        let at = 2 + 10 * i;
        out[at..at + 2].copy_from_slice(&(i as u16).to_le_bytes());
        out[at + 2..at + 10].copy_from_slice(&v.to_le_bytes());
    }
    out
}

/// `PQVERF02` statements root of the batch of two association proofs, one per link in order:
/// `keccak256(2_le16 || keccak256(io(link0)) || keccak256(io(link1)))`, the verifier's batch layout.
pub fn association_statements_root(
    pool_scope: &[u8; 32],
    links: &[[u8; 32]; 2],
    clean_root: &[u8; 32],
    bad_gap_root: &[u8; 32],
) -> [u8; 32] {
    let mut buf = [0u8; 66];
    buf[..2].copy_from_slice(&2u16.to_le_bytes());
    for (k, link) in links.iter().enumerate() {
        let io = public_io(&association_public_words(pool_scope, link, clean_root, bad_gap_root));
        buf[2 + 32 * k..34 + 32 * k].copy_from_slice(&keccak256_hash(&io));
    }
    keccak256_hash(&buf)
}

/// The `(poi_link_commit0, poi_link_commit1)` pairs an `EXECUTE_POOL5_JOINSPLIT` instruction's data
/// (opcode included) carries: one for a single JoinSplit, two for an ordered pair. `None` for
/// other instructions.
pub fn joinsplit_links(data: &[u8]) -> Option<([[u8; 32]; 2], Option<[[u8; 32]; 2]>)> {
    let (&op, body) = data.split_first()?;
    if op != crate::coreceipt_flash::ix::EXECUTE_POOL5_JOINSPLIT {
        return None;
    }
    let width = ExecutePool5JoinSplitArgs::BODY_LEN;
    let links = |at: usize| -> Option<[[u8; 32]; 2]> {
        let a = ExecutePool5JoinSplitArgs::decode(body.get(at..at + width)?)?;
        Some([a.poi_link_commit0, a.poi_link_commit1])
    };
    let first = links(0)?;
    let pair = body.len() == 2 * width
        || body.len() == 2 * width + crate::pool5::refresh::PREFIX_PROOF_BYTES;
    let single = body.len() == width || body.len() == width + crate::pool5::refresh::PREFIX_PROOF_BYTES;
    match (single, pair) {
        (true, _) => Some((first, None)),
        (_, true) => Some((first, Some(links(width)?))),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ring_keeps_the_last_sixteen_pairs() {
        let mut r = Pool5AssociationRoots::new([1; 32], [2; 32], 254);
        assert!(r.latest().is_none());
        assert!(r.publish([0; 32], [3; 32]).is_none());
        for k in 1..=20u8 {
            r.publish([k; 32], [k ^ 0x80; 32]).unwrap();
        }
        assert_eq!(r.latest(), Some(([20; 32], [20 ^ 0x80; 32])));
        assert!(!r.holds(&[4; 32], &[4 ^ 0x80; 32]));
        assert!(r.holds(&[5; 32], &[5 ^ 0x80; 32]));
        assert!(!r.holds(&[5; 32], &[6 ^ 0x80; 32]));
        assert!(!r.only_latest());
        let mut buf = [0u8; Pool5AssociationRoots::LEN];
        r.pack(&mut buf).unwrap();
        assert_eq!(Pool5AssociationRoots::unpack(&buf), Some(r));
    }

    #[test]
    fn a_revoking_publication_keeps_only_its_own_pair() {
        let mut r = Pool5AssociationRoots::new([1; 32], [2; 32], 254);
        for k in 1..=3u8 {
            r.publish([k; 32], [k ^ 0x80; 32]).unwrap();
        }
        let (c, b, revoke) = decode_publish(&encode_publish(&[9; 32], &[8; 32], true)[1..]).unwrap();
        assert!(revoke);
        r.revoke_earlier();
        r.publish(c, b).unwrap();
        assert!(r.only_latest());
        assert!(r.holds(&[9; 32], &[8; 32]));
        assert!(!r.holds(&[3; 32], &[3 ^ 0x80; 32]));
        assert_eq!(r.seq, 4);
        let mut body = encode_publish(&[9; 32], &[8; 32], false);
        assert_eq!(decode_publish(&body[1..]).map(|d| d.2), Some(false));
        body[65] = 2;
        assert!(decode_publish(&body[1..]).is_none());
    }

    #[test]
    fn statement_binds_scope_links_and_roots() {
        let base = association_statements_root(&[1; 32], &[[2; 32], [3; 32]], &[4; 32], &[5; 32]);
        assert_ne!(base, association_statements_root(&[9; 32], &[[2; 32], [3; 32]], &[4; 32], &[5; 32]));
        assert_ne!(base, association_statements_root(&[1; 32], &[[3; 32], [2; 32]], &[4; 32], &[5; 32]));
        assert_ne!(base, association_statements_root(&[1; 32], &[[2; 32], [3; 32]], &[5; 32], &[4; 32]));
    }

    #[test]
    fn links_come_from_single_and_paired_joinsplits_only() {
        let args = |l0: u8, l1: u8| ExecutePool5JoinSplitArgs {
            pool_root: [7; 32], nf0: [8; 32], nf1: [9; 32], cm_out0: [10; 32], cm_out1: [11; 32],
            pub_asset: [0; 32], public_withdraw_amount: 0, relayer_fee: 0,
            poi_link_commit0: [l0; 32], poi_link_commit1: [l1; 32], memo_hash: [0; 32], decimals: 0,
        };
        let one = args(1, 2).encode_bytes();
        assert_eq!(joinsplit_links(&one), Some(([[1; 32], [2; 32]], None)));
        let mut two = one.to_vec();
        two.extend_from_slice(&args(3, 4).encode_bytes()[1..]);
        assert_eq!(joinsplit_links(&two), Some(([[1; 32], [2; 32]], Some([[3; 32], [4; 32]]))));
        let mut other = one;
        other[0] = crate::coreceipt_flash::ix::SPEND_POOL5_PRIVATE;
        assert_eq!(joinsplit_links(&other), None);
        assert_eq!(joinsplit_links(&one[..100]), None);
    }
}
