//! Portable checkpoint for the local Solana D12 host.
//!
//! Keep the latest digest in independent, rollback-protected storage.
//! The digest authenticates one complete snapshot relative to that trust
//! anchor. It does not establish finality, reserve backing or valid prior
//! transitions. A sender who supplies both bytes and pin can substitute
//! history. Two reopened copies can diverge. Only one host may order effects.
//!
//! A checkpoint has no wallet keys, proofs, prompts or note openings. Its
//! liabilities and the association of channel nullifiers to refund positions
//! are sensitive. Transfer it privately. Only publish encrypted discovery
//! frames to a pool intended for export.
use super::{ChainDomain, ChainShieldedPool, NoteDiscoveryEnvelope};
use dreggference_wire::{
    pool5::POOL5_QUAD_DEPTH,
    pool5_discovery::{v3_envelope, TREE_POOL5_L1, V3_FRAME_LEN},
    receipt::sha256,
};
use std::collections::{BTreeMap, HashSet};

#[cfg(unix)]
#[path = "journal.rs"]
pub(super) mod journal;

type Word = [u8; 32];
const MAGIC: &[u8; 8] = b"DRGPLD01";
// Only states carrying outstanding reservations use this extension. The
// original domain still authenticates every byte, including the magic.
const RESERVED_MAGIC: &[u8; 8] = b"DRGPLD02";
const DOMAIN: &[u8] = b"DREGGFI/SOLANA-D12/LEDGER/v1";
const SINGLE: usize = NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES;
// V1 limits reconstruction cost separately from payload length. Larger
// deployments need an authenticated history service or incremental sync.
// LEAVES, MARKERS and MEMOS, and what one spend appends, are printed from
// dreggference/lean/Dreggference/D12Room.lean when this crate is built.
include!(concat!(env!("OUT_DIR"), "/d12_room.rs"));
const ASSETS: usize = 1024;

/// Leaves, spent markers and delivery frames appended by one private
/// payment. A retained ticket holds exactly this much of a checkpoint.
pub const SPEND_SHAPE: [usize; 3] = [SPEND_LEAVES, SPEND_MARKERS, SPEND_FRAMES];

// Compiled from the same Lean file by build.rs. step64_eq, room64_iff,
// split64_iff and onward64_iff there relate each export to its statement
// over natural numbers. Unboxed words in and one out: every bit pattern is
// valid and no pointer crosses the boundary.
unsafe extern "C" {
    safe fn dww_d12_room(leaves: u64, markers: u64, memos: u64, tickets: u64) -> u8;
    safe fn dww_d12_split(balance: u64, amount: u64) -> u64;
    safe fn dww_d12_onward(balance: u64, amount: u64, cap: u64) -> u64;
    #[allow(clippy::too_many_arguments)]
    safe fn dww_d12_step(
        kind: u8,
        scope: u8,
        root: u8,
        nonzero: u8,
        distinct: u8,
        unspent: u8,
        cms: u8,
        same: u8,
        positive: u8,
        held: u8,
        leaves: u64,
        cap: u64,
        n: u64,
        bal: u64,
        lo: u64,
        hi: u64,
    ) -> u8;
    #[allow(clippy::too_many_arguments)]
    safe fn dww_d12_auction(
        assets: u8,
        nonzero: u8,
        distinct: u8,
        unspent: u8,
        cms: u8,
        same: u8,
        leaves: u64,
        cap: u64,
        n: u64,
        bal0: u64,
        lo0: u64,
        hi0: u64,
        bal1: u64,
        lo1: u64,
        hi1: u64,
    ) -> u8;
}

/// The kind of an append, as D12Room.Facts numbers it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Kind {
    Credit = 0,
    Spend = 1,
    Collect = 2,
}

/// D12Room.Facts: what the host computes about one append before admitting
/// it. The facts that need the pool's sets and the appended notes are
/// computed here; everything else is decided by the compiled Lean.
/// `same` and `positive` concern a credit's notes (every note of the
/// credited asset, every amount positive) and `held` the ticket a spend
/// releases. `amount` is the debit, or the credited total.
pub(super) struct Facts {
    pub kind: Kind,
    pub scope: bool,
    pub root: bool,
    pub nonzero: bool,
    pub distinct: bool,
    pub unspent: bool,
    pub cms: bool,
    pub same: bool,
    pub positive: bool,
    pub held: bool,
    pub leaves: u32,
    pub cap: u64,
    pub n: usize,
    pub bal: u64,
    pub amount: u128,
}

/// D12Room.step64, the admission of D12Ledger.step: zero admits, otherwise
/// the first refused check, as listed in D12Room.lean.
pub(super) fn admit(f: &Facts) -> u8 {
    let b = u8::from;
    dww_d12_step(
        f.kind as u8,
        b(f.scope),
        b(f.root),
        b(f.nonzero),
        b(f.distinct),
        b(f.unspent),
        b(f.cms),
        b(f.same),
        b(f.positive),
        b(f.held),
        f.leaves.into(),
        f.cap,
        f.n as u64,
        f.bal,
        f.amount as u64,
        (f.amount >> 64) as u64,
    )
}

/// What the host computes about a funded auction's settlement before
/// D12Room.auction64 admits it: whether its two assets differ, whether its
/// locks are nonzero, distinct and unconsumed, whether its commitments are
/// nonzero and every note is of one of the two assets, and each asset's
/// vault balance and credited total.
pub(super) struct AuctionFacts {
    pub assets: bool,
    pub nonzero: bool,
    pub distinct: bool,
    pub unspent: bool,
    pub cms: bool,
    pub same: bool,
    pub leaves: u32,
    pub cap: u64,
    pub n: usize,
    pub balances: [u64; 2],
    pub totals: [u128; 2],
}

/// D12Room.auction64, the admission of D12Ledger.step for an auction: zero
/// admits, otherwise the first refused check.
pub(super) fn admit_auction(f: &AuctionFacts) -> u8 {
    let b = u8::from;
    dww_d12_auction(
        b(f.assets),
        b(f.nonzero),
        b(f.distinct),
        b(f.unspent),
        b(f.cms),
        b(f.same),
        f.leaves.into(),
        f.cap,
        f.n as u64,
        f.balances[0],
        f.totals[0] as u64,
        (f.totals[0] >> 64) as u64,
        f.balances[1],
        f.totals[1] as u64,
        (f.totals[1] >> 64) as u64,
    )
}

/// The payer's change when a note worth `balance` pays `amount`. Both the
/// payment and the change must be positive. Decided by D12Room.split64.
pub fn split_change(balance: u64, amount: u64) -> Option<u64> {
    Some(dww_d12_split(balance, amount)).filter(|change| *change != 0)
}

/// The same split under an agent's cap, itself a 24-bit Bushel debit.
/// Decided by D12Room.onward64.
pub fn onward_change(balance: u64, amount: u64, cap: u64) -> Option<u64> {
    Some(dww_d12_onward(balance, amount, cap)).filter(|change| *change != 0)
}
/// Maximum file length to admit before reading a checkpoint into memory.
pub const MAX_LEDGER_BYTES: usize = 8 << 20;

// V1 header is magic, genesis, program, pool, current root, and ring digest.
// Each following section starts with a little-endian u32 count. Map/set keys
// are strictly increasing. Memos have u32 byte lengths. No native usize fields.
const _: () = assert!(
    8 + 5 * 32
        + 6 * 4
        + 32 * (LEAVES + MARKERS + LEAVES)
        + 40 * (ASSETS + LEAVES)
        + MEMOS * (4 + V3_FRAME_LEN)
        + 4 + MEMOS * 64 // optional ordered (channel, exit ticket) pairs
        <= MAX_LEDGER_BYTES
        && SINGLE <= V3_FRAME_LEN
);

fn pin(bytes: &[u8]) -> Word {
    sha256(&[DOMAIN, bytes])
}

// Rebuild both rings using the host's normal insert path. Compare the active
// positions too, since a wrong head could pass today's lookup and evict a
// different root on the very next append.
fn rings(p: &ChainShieldedPool) -> Word {
    sha256(&[
        b"DREGGFI/LEDGER/RINGS/v1",
        &(p.recent_root_head as u32).to_le_bytes(),
        &(p.recent_roots.len() as u32).to_le_bytes(),
        p.recent_roots.as_flattened(),
        &(p.checkpoint_head as u32).to_le_bytes(),
        &(p.checkpoint_roots.len() as u32).to_le_bytes(),
        p.checkpoint_roots.as_flattened(),
    ])
}

fn write_set(out: &mut Vec<u8>, set: &HashSet<Word>) {
    let mut keys: Vec<_> = set.iter().collect();
    keys.sort_unstable();
    out.extend((keys.len() as u32).to_le_bytes());
    for k in keys {
        out.extend(k);
    }
}

struct Reader<'a>(&'a [u8]);

impl<'a> Reader<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let (bytes, rest) = self.0.split_at_checked(n).ok_or("truncated ledger")?;
        self.0 = rest;
        Ok(bytes)
    }
    fn fixed<const N: usize>(&mut self) -> Result<[u8; N], String> {
        self.take(N)?
            .try_into()
            .map_err(|_| "truncated field".into())
    }
    fn count(&mut self, max: usize) -> Result<usize, String> {
        let n = u32::from_le_bytes(self.fixed()?) as usize;
        if n > max {
            return Err("ledger section too large".into());
        }
        Ok(n)
    }
    fn ordered(
        &mut self,
        max: usize,
        mut read: impl FnMut(&mut Self, Word) -> Result<(), String>,
    ) -> Result<(), String> {
        let mut previous = None;
        for _ in 0..self.count(max)? {
            let key = self.fixed()?;
            if previous.is_some_and(|old| key <= old) {
                return Err("noncanonical ledger order".into());
            }
            previous = Some(key);
            read(self, key)?;
        }
        Ok(())
    }
    fn words(&mut self, max: usize) -> Result<&'a [Word], String> {
        let count = self.count(max)?;
        Ok(self.take(count * 32)?.as_chunks::<32>().0)
    }

    fn markers(&mut self, max: usize) -> Result<&'a [Word], String> {
        let rows = self.words(max)?;
        if rows.first() == Some(&[0; 32]) || !rows.windows(2).all(|pair| pair[0] < pair[1]) {
            return Err("noncanonical ledger markers".into());
        }
        Ok(rows)
    }
}

// Keep the large fields borrowed while checking the exact pinned snapshot.
// History probes and full reconstruction share the complete V1 framing.
struct PinnedLedger<'a> {
    domain: ChainDomain,
    root: Word,
    history: Word,
    commitments: &'a [Word],
    spent: &'a [Word],
    locks: &'a [Word],
    balances: BTreeMap<Word, u64>,
    refunds: BTreeMap<Word, Option<(u32, usize)>>,
    memos: Vec<&'a [u8]>,
    retained_exits: BTreeMap<Word, Word>,
}

impl<'a> PinnedLedger<'a> {
    fn parse(bytes: &'a [u8], expected: Word) -> Result<Self, String> {
        if bytes.len() > MAX_LEDGER_BYTES || pin(bytes) != expected {
            return Err("oversized ledger or wrong ledger pin".into());
        }
        let mut r = Reader(bytes);
        let reserved = match r.take(8)? {
            magic if magic == MAGIC => false,
            magic if magic == RESERVED_MAGIC => true,
            _ => return Err("unknown ledger version".into()),
        };
        let domain = ChainDomain::Solana {
            cluster_genesis: r.fixed()?,
            program_id: r.fixed()?,
            pool_id: r.fixed()?,
        };
        let root = r.fixed()?;
        let history = r.fixed()?;
        let commitments = r.words(LEAVES)?;
        let count = commitments.len();
        let spent = r.markers(MARKERS)?;
        let locks = r.markers(count / 2)?;
        let mut balances = BTreeMap::new();
        r.ordered(ASSETS, |r, k| {
            balances.insert(k, u64::from_le_bytes(r.fixed()?));
            Ok(())
        })?;
        let mut refunds = BTreeMap::new();
        r.ordered(MEMOS.min(count), |r, k| {
            let leaf = u32::from_le_bytes(r.fixed()?);
            let memo = u32::from_le_bytes(r.fixed()?);
            let position = match (leaf, memo) {
                (u32::MAX, u32::MAX) => None,
                (u32::MAX, _) | (_, u32::MAX) => return Err("partial refund position".into()),
                _ => Some((leaf, memo as usize)),
            };
            refunds.insert(k, position);
            Ok(())
        })?;
        let mut memos = Vec::new();
        for _ in 0..r.count(MEMOS.min(count))? {
            let len = r.count(V3_FRAME_LEN)?;
            memos.push(r.take(len)?);
        }
        let mut retained_exits = BTreeMap::new();
        if reserved {
            r.ordered(refunds.len(), |r, channel| {
                retained_exits.insert(channel, r.fixed()?);
                Ok(())
            })?;
            if retained_exits.is_empty() {
                return Err("noncanonical empty exit reservation extension".into());
            }
            check_reservations(count, spent.len(), memos.len(), &refunds, &retained_exits)?;
        }
        if !r.0.is_empty() {
            return Err("trailing ledger data".into());
        }
        Ok(Self {
            domain,
            root,
            history,
            commitments,
            spent,
            locks,
            balances,
            refunds,
            memos,
            retained_exits,
        })
    }
}

// Each positive append consumes at least one leaf and one history entry.
// MAX_PINS allows an initial checkpoint plus LEAVES appends. A full
// withdrawal publishes no discovery memo and needs no new refund record.
// Each retained payment also holds the supplier and change envelopes.
// The rule is D12Room.room. This only passes the four counts to it.
fn fits(leaves: usize, markers: usize, memos: usize, tickets: usize) -> bool {
    dww_d12_room(leaves as u64, markers as u64, memos as u64, tickets as u64) == 1
}

fn check_reservations(
    leaves: usize,
    markers: usize,
    memos: usize,
    refunds: &BTreeMap<Word, Option<(u32, usize)>>,
    tickets: &BTreeMap<Word, Word>,
) -> Result<(), String> {
    if !fits(leaves, markers, memos, tickets.len())
        || tickets
            .iter()
            .any(|(nf, tag)| *tag == [0; 32] || !refunds.contains_key(nf))
    {
        return Err("invalid retained exit capacity or channel".into());
    }
    Ok(())
}

impl ChainShieldedPool {
    /// Check room for one PayWord claim and its three-output withdrawal,
    /// preserving every previously reserved exit. This is only preflight.
    pub fn check_payout_room(&self, refund: bool) -> Result<(), String> {
        let deliveries = 1 + usize::from(refund);
        if self.published_memos.len() > MEMOS - deliveries
            || !fits(
                self.leaf_commitments.len() + deliveries + SPEND_LEAVES,
                self.spent_nullifiers.len() + 1 + SPEND_MARKERS,
                self.published_memos.len() + deliveries,
                self.retained_exits.len(),
            )
        {
            return Err("local ledger has no room for payout and withdrawal".into());
        }
        Ok(())
    }

    /// Keep the next use a real choice. Reserve both delivery frames
    /// in addition to the three output positions and two nullifiers.
    /// Only commit_retained installs the ticket.
    pub fn check_retain_room(&self, refund: bool) -> Result<(), String> {
        self.check_payout_room(refund)?;
        let deliveries = 1 + usize::from(refund);
        if !fits(
            self.leaf_commitments.len() + deliveries,
            self.spent_nullifiers.len() + 1,
            self.published_memos.len() + deliveries,
            self.retained_exits.len() + 1,
        ) {
            return Err("no space for retained private delivery".into());
        }
        Ok(())
    }

    pub fn has_retained(&self, channel: Word) -> bool {
        self.retained_exits.contains_key(&channel)
    }

    fn check_checkpoint(&self) -> Result<(), String> {
        let leaves = self.leaf_commitments.len();
        let memos = &self.published_memos;
        if !matches!(self.chain, ChainDomain::Solana { .. })
            || self.pool_scope != self.chain.pool_scope()
            || self.depth() != POOL5_QUAD_DEPTH
            || self.tree.len() as usize != leaves
            || leaves > LEAVES
            || memos.len() > MEMOS.min(leaves)
            || self.vault_balances.len() > ASSETS
            || self.spent_nullifiers.len() > MARKERS
            || self.consumed_auction_locks.len() > leaves / 2
            || self.spent_nullifiers.contains(&[0; 32])
            || self.consumed_auction_locks.contains(&[0; 32])
        {
            return Err("unsupported local ledger state or size".into());
        }

        check_reservations(
            leaves,
            self.spent_nullifiers.len(),
            memos.len(),
            &self.payword_refunds,
            &self.retained_exits,
        )?;
        Self::check_deliveries(leaves, memos, &self.payword_refunds, |nf| {
            self.is_nullifier_spent(nf)
        })
    }

    fn check_deliveries(
        leaves: usize,
        memos: &[impl AsRef<[u8]>],
        refunds: &BTreeMap<Word, Option<(u32, usize)>>,
        is_spent: impl Fn(&Word) -> bool,
    ) -> Result<(), String> {
        if refunds.len() > memos.len() {
            return Err("too many refund records".into());
        }
        // A raw publication can contain arbitrary bytes. Limit V1 to the
        // canonical buckets used here. A correctly framed but unreadable
        // ciphertext is still a ledger record and must survive recovery.
        let mut i = 0;
        while i < memos.len() {
            let m = memos[i].as_ref();
            if m.len() == SINGLE && NoteDiscoveryEnvelope::decode(m).is_ok() {
                i += 1;
            } else if v3_envelope(m, TREE_POOL5_L1, 0).is_some()
                && memos
                    .get(i + 1)
                    .and_then(|m| v3_envelope(m.as_ref(), TREE_POOL5_L1, 1))
                    .is_some()
            {
                i += 2;
            } else {
                return Err("unsupported discovery frame or order".into());
            }
        }
        let mut refund_leaves = HashSet::new();
        let mut refund_memos = HashSet::new();
        for (nf, position) in refunds {
            if !is_spent(nf) {
                return Err("PayWord record without spend".into());
            }
            if let Some((leaf, memo)) = *position {
                let raw = memos.get(memo).ok_or("missing refund delivery")?.as_ref();
                if leaf as usize >= leaves
                    || !refund_leaves.insert(leaf)
                    || !refund_memos.insert(memo)
                    || (raw.len() != SINGLE
                        && (leaf == 0 || v3_envelope(raw, TREE_POOL5_L1, 1).is_none()))
                {
                    return Err("invalid PayWord refund position".into());
                }
            }
        }
        Ok(())
    }

    fn ledger_header(&self) -> Result<Vec<u8>, String> {
        self.check_checkpoint()?;
        let ChainDomain::Solana {
            cluster_genesis,
            program_id,
            pool_id,
        } = self.chain
        else {
            return Err("expected Solana pool".into());
        };
        let mut out = Vec::new();
        out.extend(if self.retained_exits.is_empty() {
            MAGIC
        } else {
            RESERVED_MAGIC
        });
        for field in [
            cluster_genesis,
            program_id,
            pool_id,
            self.current_root(),
            rings(self),
        ] {
            out.extend(field);
        }
        Ok(out)
    }

    /// Supply the pin to the next host through an authenticated channel.
    /// The checkpoint contains the entire retained ledger and no embedded pin.
    pub fn export_ledger(&self) -> Result<(Vec<u8>, [u8; 32]), String> {
        let mut out = self.ledger_header()?;
        out.extend((self.leaf_commitments.len() as u32).to_le_bytes());
        out.extend_from_slice(self.leaf_commitments.as_flattened());
        write_set(&mut out, &self.spent_nullifiers);
        write_set(&mut out, &self.consumed_auction_locks);
        out.extend((self.vault_balances.len() as u32).to_le_bytes());
        for (asset, amount) in &self.vault_balances {
            out.extend(asset);
            out.extend(amount.to_le_bytes());
        }
        out.extend((self.payword_refunds.len() as u32).to_le_bytes());
        for (nf, position) in &self.payword_refunds {
            out.extend(nf);
            let (leaf, memo) = position.map_or((u32::MAX, u32::MAX), |(l, m)| (l, m as u32));
            out.extend(leaf.to_le_bytes());
            out.extend(memo.to_le_bytes());
        }
        out.extend((self.published_memos.len() as u32).to_le_bytes());
        for frame in &self.published_memos {
            out.extend((frame.len() as u32).to_le_bytes());
            out.extend(frame);
        }
        if !self.retained_exits.is_empty() {
            out.extend((self.retained_exits.len() as u32).to_le_bytes());
            for (nf, tag) in &self.retained_exits {
                out.extend(nf);
                out.extend(tag);
            }
        }
        let digest = pin(&out);
        Ok((out, digest))
    }

    /// Private lookup for a midpoint already accepted by LocalMarket.
    /// Its pin authenticates the entire file. The current, fully reopened
    /// head supplies the validated commitment prefix. No intermediate tree
    /// or ring state is needed to locate a spend. A caller needing a pool
    /// must still reopen the selected snapshot in full.
    pub(super) fn committed_spend(
        &self,
        bytes: &[u8],
        expected: Word,
        nf: Word,
    ) -> Result<bool, String> {
        let view = PinnedLedger::parse(bytes, expected)?;
        if nf == [0; 32]
            || view.domain != self.chain
            || !self.leaf_commitments.starts_with(view.commitments)
            || !view.spent.iter().all(|key| self.is_nullifier_spent(key))
        {
            return Err("invalid spend query or inconsistent history".into());
        }
        let contains = |key: &Word| view.spent.binary_search(key).is_ok();
        Self::check_deliveries(view.commitments.len(), &view.memos, &view.refunds, contains)?;
        Ok(contains(&nf))
    }

    /// Check the independently retained pin before allocating the tree.
    /// The pin must be the latest accepted one for this deployment.
    pub fn reopen_ledger(bytes: &[u8], expected: [u8; 32]) -> Result<Self, String> {
        let view = PinnedLedger::parse(bytes, expected)?;
        let mut pool =
            Self::new(view.domain, POOL5_QUAD_DEPTH).map_err(|_| "invalid pool depth")?;
        pool.spent_nullifiers.extend(view.spent.iter().copied());
        pool.consumed_auction_locks
            .extend(view.locks.iter().copied());
        pool.vault_balances = view.balances;
        pool.payword_refunds = view.refunds;
        pool.retained_exits = view.retained_exits;
        pool.published_memos = view.memos.into_iter().map(<[u8]>::to_vec).collect();
        for &cm in view.commitments {
            let (_, tip) = pool.tree.insert(cm).ok_or("invalid ledger leaf")?;
            pool.leaf_commitments.push(cm);
            pool.record_root(pool.tree.len(), tip);
        }
        if view.root != pool.current_root() || view.history != rings(&pool) {
            return Err("inconsistent pool root history".into());
        }
        pool.check_checkpoint()?;
        Ok(pool)
    }
}

#[cfg(test)]
mod tests {
    use super::super::{
        seal_dreggfi_discovery_memo, seal_dreggfi_joinsplit_memo, DreggFiClientWallet,
        DrgPool5Note, FaceIdPrfCustody, PayWordStatus, SolanaSecurityTier, CHECKPOINT_INTERVAL,
        CHECKPOINT_ROOTS_CAP,
    };
    use super::*;
    use dreggference_wire::{
        pool5_joinsplit::pool5_joinsplit_memo_hash,
        pool5_payword::{
            payword_chain_ts12, pool5_payword_binding, prove_pool5_payword_settle_os,
            Pool5PayWordChannelTerms, Pool5PayWordSettleWitness, PAYWORD_SETTLE_MODE_TICKS,
            POOL5_PAYWORD_DEFAULT_MAX_STEPS,
        },
    };

    fn pool() -> ChainShieldedPool {
        ChainShieldedPool::new(
            ChainDomain::Solana {
                cluster_genesis: [2; 32],
                program_id: [1; 32],
                pool_id: [3; 32],
            },
            POOL5_QUAD_DEPTH,
        )
        .unwrap()
    }

    /// The linked Dreggference.D12Room.room64 at its bounds, through the
    /// calls the pool makes. A ticket holds two frames for its own later
    /// use. A collection needs room for them beyond its own deliveries, and
    /// unrelated work may not take them.
    #[test]
    fn retained_ticket_holds_two_delivery_frames() {
        // These checks read counts only. The frames are never parsed.
        let mut p = pool();
        p.published_memos = vec![vec![]; MEMOS - 4];
        assert!(p.check_retain_room(true).is_ok());
        p.published_memos.push(vec![]);
        assert!(p.check_payout_room(true).is_ok());
        assert!(p.check_retain_room(true).is_err());
        assert!(p.check_retain_room(false).is_ok());
        p.published_memos.push(vec![]);
        assert!(p.check_retain_room(false).is_err());

        // One outstanding ticket and exactly its two frames left.
        p.retained_exits.insert([7; 32], [8; 32]);
        assert!(fits(0, 0, MEMOS - 2, 1) && !fits(0, 0, MEMOS - 1, 1));
        assert!(p.check_payout_room(false).is_err());
        p.published_memos.pop();
        assert!(p.check_payout_room(false).is_ok());
        assert!(p.check_payout_room(true).is_err());
        // D12Room.consume_ticket: using the ticket takes its own reservation.
        let [l, n, m] = SPEND_SHAPE;
        for (leaves, markers, memos) in [(0, 0, MEMOS - m), (LEAVES - l, MARKERS - n, 0)] {
            assert!(fits(leaves, markers, memos, 1));
            assert!(fits(leaves + l, markers + n, memos + m, 0));
            assert!(fits(leaves + l, markers + n, memos, 0));
            assert!(!fits(leaves + l, markers + n, memos + m, 1));
        }
        // Counts beyond a limit are refused without wrapping a difference.
        for over in [LEAVES + 1, usize::MAX] {
            assert!(!fits(over, 0, 0, 0) && !fits(0, over, over, 0));
        }
        assert!(fits(LEAVES, MARKERS, MEMOS, 0) && !fits(0, 0, 0, usize::MAX));

        // The purchase decisions return the change or nothing.
        assert_eq!(split_change(8, 5), Some(3));
        assert_eq!(onward_change(8, 5, 6), Some(3));
        for (balance, amount, cap) in [(8, 0, 6), (8, 8, 8), (8, 9, 9), (8, 6, 5), (8, 5, 1 << 24)]
        {
            assert_eq!(onward_change(balance, amount, cap), None);
        }
        assert_eq!(split_change(u64::MAX, 1), Some(u64::MAX - 1));
        assert_eq!(split_change(1, u64::MAX), None);
    }

    #[test]
    fn ledger_rebuilds_wrapped_rings_and_historical_openings() {
        let mut host = pool();
        let append = |p: &mut ChainShieldedPool, n: u64| {
            let mut salt = [8; 24];
            salt[..8].copy_from_slice(&n.to_le_bytes());
            p.deposit_note(DrgPool5Note::standard([n as u8 % 2; 32], 1, [9; 32], salt))
                .unwrap()
        };
        let count = (CHECKPOINT_ROOTS_CAP as u64 + 1) * u64::from(CHECKPOINT_INTERVAL);
        for n in 0..count {
            append(&mut host, n);
        }
        let (bytes, expected) = host.export_ledger().unwrap();
        let mut other = ChainShieldedPool::reopen_ledger(&bytes, expected).unwrap();
        assert_eq!(other.known_roots(), host.known_roots());
        assert_eq!(other.checkpoint_roots(), host.checkpoint_roots());
        assert_eq!(
            other.tree().opening_at(17, count as u32 - 7),
            host.tree().opening_at(17, count as u32 - 7)
        );
        assert_eq!(other.vault_balances(), host.vault_balances());
        for n in count..count + u64::from(CHECKPOINT_INTERVAL) {
            assert_eq!(append(&mut host, n), append(&mut other, n));
        }
        assert_eq!(
            other.export_ledger().unwrap(),
            host.export_ledger().unwrap()
        );
        assert!(ChainShieldedPool::reopen_ledger(&bytes, host.export_ledger().unwrap().1).is_err());
    }

    #[test]
    fn ledger_reopens_refund_and_rejects_double_collection() {
        let mut p = pool();
        let payer = DreggFiClientWallet::from_webauthn_prf([42; 32], None).unwrap();
        let worker = DreggFiClientWallet::from_webauthn_prf([43; 32], None).unwrap();
        let custody = FaceIdPrfCustody::from_prf_secret([43; 32]).unwrap();
        let scope = p.pool_scope();
        let terms = Pool5PayWordChannelTerms::open_from_seed(
            &[81; 32],
            5,
            2,
            500,
            worker.owner_root(),
            payer.owner_root(),
        )
        .unwrap();
        let secret = [83; 32];
        let salt = [84; 24];
        let asset = [9; 32];
        let channel = terms.channel_note(asset, 10, &secret, salt);
        let (index, root) = p.deposit_note(channel).unwrap();
        let (before, old_pin) = p.export_ledger().unwrap();
        drop(p);
        let mut p = ChainShieldedPool::reopen_ledger(&before, old_pin).unwrap();
        let outputs = [
            terms.payee_proceeds_note(asset, 4, [85; 24]),
            terms.payer_refund_note(asset, 6, salt),
        ];
        let first =
            seal_dreggfi_joinsplit_memo(&worker.descriptor(), &scope, &outputs, TREE_POOL5_L1, 0)
                .unwrap();
        let mut last =
            seal_dreggfi_joinsplit_memo(&payer.descriptor(), &scope, &outputs, TREE_POOL5_L1, 1)
                .unwrap();
        last[100] ^= 1; // A wallet can recover from the authenticated leaf when decryption fails.
        let digest = pool5_joinsplit_memo_hash(&[&first, &last]);
        let witness = Pool5PayWordSettleWitness {
            depth: POOL5_QUAD_DEPTH,
            max_steps: POOL5_PAYWORD_DEFAULT_MAX_STEPS,
            pool_root: root,
            pool_scope: scope,
            asset_id: asset,
            deposit_amt: 10,
            salt_in: salt,
            leaf_idx: index.into(),
            chan_secret: secret,
            terms,
            path: p.tree().opening(index).unwrap().0,
            k: 2,
            tick_preimage: payword_chain_ts12(&terms.chan_domain(), &[81; 32], 3),
            payee_salt: outputs[0].salt,
            auth_sk: *custody.sk_spend(),
            auth_guardian_policy_root: [0; 32],
            binding: pool5_payword_binding(
                &[1; 32],
                &[3; 32],
                &scope,
                500,
                PAYWORD_SETTLE_MODE_TICKS,
                &[79; 32],
                &[80; 32],
                &digest,
            ),
        };
        let tier = SolanaSecurityTier::Everyday80;
        let (stmt, proof) = prove_pool5_payword_settle_os(&witness, tier).unwrap();
        let settle = |p: &mut ChainShieldedPool| {
            p.settle_payword(
                &stmt,
                &proof,
                tier,
                450,
                [79; 32],
                [80; 32],
                vec![first.clone(), last.clone()],
            )
        };
        assert_eq!(settle(&mut p).unwrap(), (1, 2));
        let (bytes, expected) = p.export_ledger().unwrap();
        drop(p);
        assert!(ChainShieldedPool::reopen_ledger(&before, expected).is_err());
        for hidden in [
            secret,
            witness.auth_sk,
            [42; 32],
            [43; 32],
            witness.tick_preimage,
        ] {
            assert!(!bytes.windows(32).any(|w| w == hidden));
        }
        let mut p = ChainShieldedPool::reopen_ledger(&bytes, expected).unwrap();
        assert!(p.is_nullifier_spent(&stmt.nf));
        assert!(settle(&mut p).is_err());
        assert_eq!(p.export_ledger().unwrap(), (bytes, expected));
        assert_eq!(p.published_memos(), &[first, last]);
        let PayWordStatus::Refund {
            ticks,
            output,
            spent: false,
        } = payer
            .payword_status(&p, &terms, &channel, index.into(), &secret)
            .unwrap()
        else {
            panic!("missing refund");
        };
        assert_eq!(
            (ticks, output.note, output.leaf_idx, output.memo_index),
            (2, outputs[1], 2, 1)
        );
    }

    #[test]
    fn ledger_rejects_unknown_formats_and_noncanonical_markers() {
        let mut p = pool();
        assert!(ChainShieldedPool::new(p.chain(), 2)
            .unwrap()
            .export_ledger()
            .is_err());
        let evm = ChainDomain::Evm {
            chain_id: 1,
            vault_address: [3; 20],
            pool_id: [4; 32],
        };
        assert!(ChainShieldedPool::new(evm, POOL5_QUAD_DEPTH)
            .unwrap()
            .export_ledger()
            .is_err());
        let recipient = DreggFiClientWallet::from_webauthn_prf([99; 32], None)
            .unwrap()
            .descriptor();
        for n in [1, 2, 3, 4] {
            let note = DrgPool5Note::standard([5; 32], n, recipient.owner_root, [n as u8; 24]);
            let (index, _) = p.deposit_note(note).unwrap();
            p.publish_memo(
                seal_dreggfi_discovery_memo(
                    &recipient.ek_1024,
                    &recipient.dir_id,
                    &p.pool_scope(),
                    &note,
                    index.into(),
                    &[],
                )
                .unwrap(),
            );
        }
        // Index-only fixture for locks, spent markers and exhaustion.
        p.consumed_auction_locks.extend([[14; 32], [13; 32]]);
        p.spent_nullifiers.extend([[11; 32], [10; 32]]);
        p.payword_refunds.insert([10; 32], None);
        let (bytes, expected) = p.export_ledger().unwrap();
        let reopened = ChainShieldedPool::reopen_ledger(&bytes, expected).unwrap();
        assert_eq!(reopened.consumed_auction_locks, p.consumed_auction_locks);
        assert_eq!(reopened.payword_refunds, p.payword_refunds);
        assert_eq!(reopened.export_ledger().unwrap(), (bytes.clone(), expected));
        assert!(p.committed_spend(&bytes, expected, [10; 32]).unwrap());
        assert!(!p.committed_spend(&bytes, expected, [12; 32]).unwrap());
        assert!(p.committed_spend(&bytes, expected, [0; 32]).is_err());
        let malformed = |b: &[u8]| {
            assert!(ChainShieldedPool::reopen_ledger(b, pin(b)).is_err());
            assert!(p.committed_spend(b, pin(b), [10; 32]).is_err());
        };
        for end in [0, 7, 32, 168, bytes.len() - 1] {
            malformed(&bytes[..end]);
        }
        let mut trailing = bytes.clone();
        trailing.push(0);
        malformed(&trailing);
        let mut bad = bytes.clone();
        bad[168..172].copy_from_slice(&u32::MAX.to_le_bytes());
        malformed(&bad);
        let start = 172 + 4 * 32 + 4;
        for v in [0, 10, 12] {
            let mut bad = bytes.clone();
            bad[start + 32..start + 64].fill(v);
            if v == 12 {
                // A valid but different spent set leaves the Merkle root unchanged.
                assert!(ChainShieldedPool::reopen_ledger(&bad, expected).is_err());
                assert_eq!(
                    ChainShieldedPool::reopen_ledger(&bad, pin(&bad))
                        .unwrap()
                        .current_root(),
                    p.current_root()
                );
            } else {
                malformed(&bad);
            }
        }
        // Full reopen additionally reconstructs the actual root and ring
        // history. Midpoints always require the *original* accepted pin.
        for offset in [0, 104, 136, 172] {
            let mut bad = bytes.clone();
            bad[offset] ^= 1;
            assert!(p.committed_spend(&bad, expected, [10; 32]).is_err());
            assert!(ChainShieldedPool::reopen_ledger(&bad, pin(&bad)).is_err());
        }
        p.published_memos[0] = vec![1; 32];
        assert!(p.export_ledger().is_err());
    }

    /// The transitions Dreggference.D12Ledger.step takes on the appends of
    /// D12LedgerVectors.lean, printed when this crate is built, replayed on
    /// this ledger: each append is admitted or refused with the same code,
    /// and afterwards the leaves, spent nullifiers, frames, PayWord records,
    /// tickets and both vaults agree. As in `LocalMarket`, an append counts
    /// once `export_ledger` accepts the result, and a refused append leaves
    /// the ledger unchanged. Ticket installation, as `commit_retained` does
    /// it, and frame publication are made by the test.
    #[test]
    fn d12_ledger_replays_lean_vectors() {
        use super::super::{DreggFiRouterError as E, Pool5Error as P};
        use dreggference_wire::{
            pool5::Pool5SpendPublic, pool5_discovery::TREE_POOL5_L1,
            pool5_payword::Pool5PayWordSettlePublic,
        };
        let text = include_str!(concat!(env!("OUT_DIR"), "/d12_vectors.txt"));
        let wallet = DreggFiClientWallet::from_webauthn_prf([42; 32], None).unwrap();
        let owner = wallet.descriptor();
        let word = |n: u64| {
            let mut w = [0u8; 32];
            w[..8].copy_from_slice(&n.to_le_bytes());
            w
        };
        let code = |e: &E| match e {
            E::InvalidConfig(_) => 1,
            E::TamperDetected(m) if m.contains("ticket") => 13,
            E::TamperDetected(_) => 2,
            E::RelayerRejected(_) => 14,
            E::Pool5(P::UnknownRoot) => 3,
            E::Pool5(P::ZeroNullifier) => 4,
            E::Pool5(P::DuplicateNullifier) => 5,
            E::Pool5(P::NullifierAlreadySpent) => 6,
            E::Pool5(P::PoolFull) => 7,
            E::Pool5(P::InsufficientVaultFunds) => 8,
            E::Pool5(P::ZeroLeaf) => 9,
            E::Pool5(P::Overflow) => 10,
            E::Pool5(P::AssetMismatch) => 11,
            other => panic!("unexpected refusal {other:?}"),
        };
        let mut p = pool();
        let mut admitted = HashSet::new();
        for line in text.lines() {
            let (op, after) = line.split_once(" = ").unwrap();
            let mut t = op.split_whitespace();
            let kind = t.next().unwrap();
            let mut num = || -> u64 { t.next().unwrap().parse().unwrap() };
            let notes = |num: &mut dyn FnMut() -> u64| {
                (0..num()).map(|_| [num(), num(), num(), num()]).collect::<Vec<_>>()
            };
            let scope = p.pool_scope();
            let frame_pair = |p: &ChainShieldedPool| {
                let pair = [1, 2].map(|i| DrgPool5Note::standard(word(9), i, owner.owner_root, [i as u8; 24]));
                [0, 1].map(|slot| {
                    seal_dreggfi_joinsplit_memo(&owner, &p.pool_scope(), &pair, TREE_POOL5_L1, slot)
                        .unwrap()
                })
            };
            let before = p.clone();
            let result: Result<(), u64> = match kind {
                "credit" => {
                    let asset = num();
                    let outs = notes(&mut num);
                    let built: Vec<_> = outs
                        .iter()
                        .enumerate()
                        .map(|(i, &[_, a, amount, _])| {
                            DrgPool5Note::standard(word(a), amount, owner.owner_root, [(i % 255) as u8 + 1; 24])
                        })
                        .collect();
                    match built.as_slice() {
                        [one] => p.deposit_note(*one).map(|_| ()),
                        many => p.settle_shielded_proceeds(&word(asset), many).map(|_| ()),
                    }
                    .map_err(|e| code(&e))
                }
                "spend" => {
                    let (known_scope, known_root) = (num() == 1, num() == 1);
                    let burn: Vec<u64> = (0..num()).map(|_| num()).collect();
                    let (asset, debit) = (num(), num());
                    let outs = notes(&mut num);
                    let frames = num();
                    let release = t.next().unwrap();
                    let stmt = Pool5SpendPublic {
                        pool_root: if known_root { p.current_root() } else { [9; 32] },
                        pool_scope: if known_scope { scope } else { [7; 32] },
                        nf0: word(burn[0]),
                        nf1: word(burn[1]),
                        cm_out: [0, 1, 2].map(|i| word(outs[i][0])),
                        pub_asset: word(asset),
                        pub_out: debit,
                        binding: [0; 32],
                    };
                    let release = release.parse::<u64>().ok().map(word);
                    p.apply_spend_releasing(&stmt, release)
                        .map_err(|e| code(&e))
                        .map(|_| {
                            let pair = frame_pair(&p);
                            for frame in pair.into_iter().take(frames as usize) {
                                p.publish_memo(frame);
                            }
                        })
                }
                "collect" => {
                    let (known_scope, known_root) = (num() == 1, num() == 1);
                    let channel = num();
                    let outs = notes(&mut num);
                    let keep = num() == 1;
                    match outs.as_slice() {
                        [] | [_] | [_, _] => {
                            let stmt = Pool5PayWordSettlePublic {
                                pool_root: if known_root { p.current_root() } else { [9; 32] },
                                pool_scope: if known_scope { scope } else { [7; 32] },
                                nf: word(channel),
                                payee_proceeds_cm: outs.first().map_or([0; 32], |o| word(o[0])),
                                payer_refund_cm: outs.get(1).map_or([0; 32], |o| word(o[0])),
                                expiry_slot: 500,
                                settle_mode: 0,
                                binding: [0; 32],
                            };
                            let envelopes = if outs.len() == 2 {
                                frame_pair(&p).to_vec()
                            } else {
                                let note = DrgPool5Note::standard(word(9), 1, owner.owner_root, [3; 24]);
                                let leaf = p.tree().len().into();
                                vec![seal_dreggfi_discovery_memo(
                                    &owner.ek_1024, &owner.dir_id, &scope, &note, leaf, b"",
                                )
                                .unwrap()]
                            };
                            p.apply_verified_payword(&stmt, envelopes)
                                .map_err(|e| code(&e))
                                .map(|_| {
                                    if keep {
                                        p.retained_exits.insert(word(channel), [1; 32]);
                                    }
                                })
                        }
                        // A PayWord statement has room for two outputs.
                        _ => Err(14),
                    }
                }
                other => panic!("unknown append {other}"),
            };
            let result = result.and_then(|()| p.export_ledger().map(|_| ()).map_err(|_| 12));
            if result.is_err() {
                p = before;
            } else {
                admitted.insert(kind);
            }
            let got = format!(
                "{} {} {} {} {} {} {} {}",
                result.err().unwrap_or(0),
                p.tree().len(),
                p.spent_nullifier_count(),
                p.published_memos().len(),
                p.payword_refunds.len(),
                p.retained_exits.len(),
                p.vault_balance(&word(1)),
                p.vault_balance(&word(2)),
            );
            assert_eq!(got, after, "{op}");
        }
        assert_eq!(admitted.len(), 3);
    }
}
