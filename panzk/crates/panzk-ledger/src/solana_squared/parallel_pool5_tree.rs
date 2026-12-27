// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fork/join over checked Pool5 leg snapshots and closed custody batches.
//!
//! The two trees have different coordinates. A spend consumes two nullifiers
//! and appends three notes. A batch can contain many spends or none. Only
//! registered batch children enter the custody book. A note summary alone
//! is never evidence for a ledger transition or a reason to issue credit.
//!
//! See Lean `ParallelPool5TreePcd` and `SplitRangeProverMarket`. Scheduling
//! takes place in the caller's bounded Rayon pool. No shared accumulator,
//! lease, queue mutation or global payment side effect is needed.

use std::collections::BTreeMap;
use std::ops::Range;

use dsig_solana_wire::{
    bridge_vault::{self as vault, InboxRecordV3, SettleStatementV3},
    keccak::HostKeccak256,
    ssqbdec2::WiredProverKey,
};

use super::{
    Digest, LegStatement, fission,
    shielded_amm::{ANCHORS, Hash, Op, ShieldedLeg, SpendReceiver, View},
    shielded_note::bytes,
    step::{
        LIMIT, Root,
        closed::custody,
        fold::{Child, Keys, Told, fold_book},
        narrow,
    },
};

/// EVM / Aurora depth-16 wire only. Never substitute it for the native
/// DRGPQN1 (TurboSHAKE, 12 rounds) frontier.
pub struct Drgqn5kQuadHash;

impl Drgqn5kQuadHash {
    fn block(children: &[Hash; 4]) -> [u64; 25] {
        let mut rate = [0u8; 136];
        rate[..7].copy_from_slice(b"DRGQN5K");
        rate[7..135].copy_from_slice(children.as_flattened());
        rate[135] = 0x81;
        let mut lanes = [0; 25];
        for (word, chunk) in lanes.iter_mut().zip(rate.chunks_exact(8)) {
            *word = u64::from_le_bytes(chunk.try_into().expect("one lane"));
        }
        lanes
    }

    pub fn hash(children: &[Hash; 4]) -> Hash {
        let mut state = Self::block(children);
        keccak::f1600(&mut state);
        bytes(&[state[0], state[1], state[2], state[3]])
    }
}

/// Highest differing bit of first and last, exactly prover_market::split.
/// Half-open, including ranges crossing a power-of-two boundary.
pub fn split(range: Range<u64>) -> Option<u64> {
    let last = range.end.checked_sub(1)?;
    if last <= range.start {
        return None;
    }
    Some(last & (u64::MAX << (63 - (range.start ^ last).leading_zeros())))
}

fn reduce<T: Send>(
    range: Range<u64>,
    leaf: &(impl Fn(u64) -> Result<T, String> + Sync),
    join: &(impl Fn(T, T) -> Result<T, String> + Sync),
) -> Result<T, String> {
    if range.is_empty() {
        return Err("empty proof range".into());
    }
    let Some(mid) = split(range.clone()) else {
        return leaf(range.start);
    };
    let (l, r) = rayon::join(
        || reduce(range.start..mid, leaf, join),
        || reduce(mid..range.end, leaf, join),
    );
    join(l?, r?)
}

/// Pinned once by the caller from the ledger and the account's registered key.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pool5Scope {
    pub instance: Root,
    pub account: Digest,
    pub key_digest: Digest,
    pub receiver: SpendReceiver,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Boundary {
    pub scope: Pool5Scope,
    pub at_leg: u64,
    pub next: u64,
    pub state: Root,
    /// Oldest first, including the most recent post-leg root.
    pub anchors: Vec<Hash>,
}

impl Boundary {
    pub fn of(scope: Pool5Scope, at_leg: u64, view: &View) -> Self {
        Self {
            scope,
            at_leg,
            next: u64::from(view.notes.note_count()),
            state: view.commitment(),
            anchors: view.anchors.clone(),
        }
    }
}

/// Positive magnitudes of the two public debits. The explicit exit fee is
/// included in native, not added a second time. Transaction-level Pay fees
/// are established by the rest of the transaction, not by this leg.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Totals {
    pub native: u64,
    pub token: u64,
    pub fee: u64,
}

impl Totals {
    fn then(self, b: Self) -> Result<Self, String> {
        Ok(Self {
            native: self.native.checked_add(b.native).ok_or("native debit overflow")?,
            token: self.token.checked_add(b.token).ok_or("token debit overflow")?,
            fee: self.fee.checked_add(b.fee).ok_or("fee overflow")?,
        })
    }

    fn debits([native, token]: [i64; 2], fee: u64) -> Result<Self, String> {
        // No wrapping negation or cancellation of an unsupported credit.
        if native > 0 || token > 0 {
            return Err("a spend cannot credit the pool".into());
        }
        let (native, token) = (native.unsigned_abs(), token.unsigned_abs());
        if native >= LIMIT || token >= LIMIT || (native != 0 && token != 0) || fee > native {
            return Err("invalid Pool5 movement".into());
        }
        Ok(Self { native, token, fee })
    }
}

/// Only the checked leg adapter constructs a leaf outside this module.
/// A worker receives its own pre-state and unspent openings.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pool5LeafSummary {
    pre: Boundary,
    post: Boundary,
    req_anchor: Hash,
    new_root: Hash,
    nfs: [Hash; 2],
    totals: Totals,
}

impl Pool5LeafSummary {
    /// The enclosing ledger still checks its transaction, nonce, and deliveries.
    pub fn verify(scope: Pool5Scope, at_leg: u64, leg: &ShieldedLeg, st: &LegStatement) -> Result<Self, String> {
        if crate::checked::is_deferring() {
            return Err("finish deferred checks before making a Pool5 receipt".into());
        }
        if scope.key_digest != leg.key.digest() || scope.account != st.key || narrow(&st.key).is_none() {
            return Err("another Pool5 account or verifier key".into());
        }
        let (spend, fee) = match &leg.op {
            Op::Exit { spend, fee, .. } => (spend, *fee),
            Op::Renew { spend, .. } | Op::Pay { spend, .. } => (spend, 0),
            _ => return Err("expected a two-input Pool5 spend".into()),
        };
        let totals = Totals::debits(fission::moved(st, leg.key.asset)?, fee)?;
        let after = leg.verified_view(&scope.instance, st, &fission::Book::default(), scope.receiver)?;
        let mut nfs = spend.nullifiers;
        nfs.sort_unstable();
        let leaf = Self {
            pre: Boundary::of(scope, at_leg, &leg.before),
            post: Boundary::of(scope, at_leg.checked_add(1).ok_or("leg index overflow")?, &after),
            req_anchor: spend.anchor,
            new_root: *after.anchors.last().ok_or("missing new anchor")?,
            nfs,
            totals,
        };
        leaf.check()?;
        Ok(leaf)
    }

    pub fn indices(&self) -> Range<u64> {
        self.pre.next..self.post.next
    }

    fn check(&self) -> Result<(), String> {
        let (a, b) = (&self.pre, &self.post);
        if a.scope != b.scope
            || a.at_leg.checked_add(1) != Some(b.at_leg)
            || a.next.checked_add(3) != Some(b.next)
            || b.next > 1 << 32
        {
            return Err("Pool5 frontier gap".into());
        }
        if self.nfs[0] == [0; 32] || self.nfs[0] >= self.nfs[1] {
            return Err("zero, unordered or repeated nullifier".into());
        }
        if a.anchors.len() > ANCHORS || self.req_anchor == [0; 32] || !a.anchors.contains(&self.req_anchor) {
            return Err("anchor outside the pre-leg window".into());
        }
        let skip = usize::from(a.anchors.len() == ANCHORS);
        if b.anchors.split_last() != Some((&self.new_root, &a.anchors[skip..])) {
            return Err("wrong post-leg anchor window".into());
        }
        Ok(())
    }
}

/// A job ID uses batch indices (not note slots) when attributing settlement work.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Work {
    Child(u64),
    Fold { range: Range<u64>, mid: u64 },
    Root(Range<u64>),
}

impl Work {
    pub fn weight(&self) -> u64 {
        match self {
            Self::Child(_) => 2,
            Self::Fold { .. } | Self::Root(_) => 8,
        }
    }
}

/// First accepted maker of each canonical job, as recorded by the caller.
/// This computes weights only. The journal awards credit after settlement.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SettlerPay(pub BTreeMap<Hash, u64>);

impl SettlerPay {
    pub fn attribute(range: Range<u64>, maker: impl Fn(&Work) -> Option<Hash>) -> Result<Self, String> {
        if range.is_empty() {
            return Err("empty work range".into());
        }
        let mut out = BTreeMap::<Hash, u64>::new();
        let mut add = |job| {
            let by = maker(&job).ok_or("missing accepted maker")?;
            let w = out.entry(by).or_default();
            *w = w.checked_add(job.weight()).ok_or("work weight overflow")?;
            Ok::<_, String>(())
        };
        let mut stack = vec![range.clone()];
        while let Some(r) = stack.pop() {
            if let Some(mid) = split(r.clone()) {
                stack.push(mid..r.end);
                stack.push(r.start..mid);
                add(Work::Fold { range: r, mid })?;
            } else {
                add(Work::Child(r.start))?;
            }
        }
        add(Work::Root(range))?;
        Ok(Self(out))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pool5TreeAccumulator {
    pre: Boundary,
    post: Boundary,
    nfs: Vec<Hash>,
    totals: Totals,
}

impl Pool5TreeAccumulator {
    pub fn leaf(leaf: Pool5LeafSummary) -> Result<Self, String> {
        leaf.check()?;
        Ok(Self {
            pre: leaf.pre,
            post: leaf.post,
            nfs: leaf.nfs.to_vec(),
            totals: leaf.totals,
        })
    }

    /// Any adjacent subranges can be joined. In particular a right worker
    /// cannot invent, revive or reorder anchors in its incoming ring.
    pub fn join(self, right: Self) -> Result<Self, String> {
        if self.post != right.pre {
            return Err("non-contiguous Pool5 boundary".into());
        }
        let totals = self.totals.then(right.totals)?;
        let mut nfs = Vec::with_capacity(self.nfs.len() + right.nfs.len());
        let (mut a, mut b) = (self.nfs.as_slice(), right.nfs.as_slice());
        while let (Some((x, xs)), Some((y, ys))) = (a.split_first(), b.split_first()) {
            match x.cmp(y) {
                std::cmp::Ordering::Less => {
                    nfs.push(*x);
                    a = xs;
                }
                std::cmp::Ordering::Greater => {
                    nfs.push(*y);
                    b = ys;
                }
                std::cmp::Ordering::Equal => return Err("intra-tree double spend".into()),
            }
        }
        nfs.extend_from_slice(a);
        nfs.extend_from_slice(b);
        Ok(Self {
            pre: self.pre,
            post: right.post,
            nfs,
            totals,
        })
    }

    /// Verify independent snapshots in parallel and tie the result to the
    /// trusted *external* boundary. An arbitrary internally consistent chain
    /// from a different fork cannot initialize this fold.
    pub fn parallel(
        start: &Boundary,
        end: u64,
        worker: impl Fn(u64) -> Result<Pool5LeafSummary, String> + Sync,
    ) -> Result<Self, String> {
        let root = reduce(
            start.at_leg..end,
            &|i| {
                let leaf = worker(i)?;
                if leaf.pre.at_leg != i {
                    return Err("wrong Pool5 worker range".into());
                }
                Self::leaf(leaf)
            },
            &Self::join,
        )?;
        if root.pre != *start {
            return Err("unanchored Pool5 prefix".into());
        }
        Ok(root)
    }

    pub fn range(&self) -> Range<u64> {
        self.pre.at_leg..self.post.at_leg
    }
    pub fn before(&self) -> &Boundary {
        &self.pre
    }
    pub fn after(&self) -> &Boundary {
        &self.post
    }
    pub fn nullifiers(&self) -> &[Hash] {
        &self.nfs
    }
    pub fn totals(&self) -> Totals {
        self.totals
    }
}

/// Public work after closing. The proof returned by the worker must leave
/// exactly this statement and no residual claims. `records` are the vault's
/// corresponding inbox records, not an unauthenticated end counter.
#[derive(Clone, Debug)]
pub struct AnchoredBatch {
    pub seq: u64,
    pub epoch: u64,
    pub closed: Told,
    pub records: Vec<InboxRecordV3>,
    pub ref_slot: u64,
    pub rotation: Hash,
    pub data: Hash,
}

/// Pins and next cursors from the current vault and the registered book.
/// Keep the L1 settlement counter distinct from the first L2 batch number.
#[derive(Clone, Debug)]
pub struct SpanBatchCoalescer {
    pub vault: Hash,
    pub chain: Digest,
    pub committee: Hash,
    pub epoch: u64,
    pub first: u64,
    pub pre: Root,
    pub inbox: u64,
    pub previous: Hash,
    pub registry: Root,
    pub batch_circuit: Hash,
}

#[derive(Clone, Copy, Debug)]
enum Schedule {
    ProofOnly,
    Committee(u64),
}

/// One candidate for custodySpanBook, followed by one wired decision.
/// Planning borrows the queue. Discarding a failed job consumes nothing.
#[derive(Debug)]
pub struct CustodySpanJob<'a> {
    batches: &'a [AnchoredBatch],
    end: u64,
    schedule: Schedule,
    registry: Root,
    batch_circuit: Hash,
    statement: SettleStatementV3,
    data: Hash,
    told: Told,
}

impl SpanBatchCoalescer {
    pub const MAX_BATCHES: usize = 64;

    /// Longest admissible proof prefix. Return a singleton immediately on
    /// a quiet queue. Never skip a gap, cross a rotation or wait for padding.
    pub fn plan<'a>(&self, queue: &'a [AnchoredBatch]) -> Result<Option<CustodySpanJob<'a>>, String> {
        self.plan_if(queue, |_| Some(Schedule::ProofOnly))
    }

    /// Current quorum_seat::joined also requires a power of two and an
    /// allocated nonce for this exact span. Look up span_of and nonce_of in
    /// the runtime. The callback only reads the schedule, it must not sign.
    /// A singleton reuses the first batch's existing level-zero nonce, data
    /// root and approval, exactly as in quorum_seat::joined.
    pub fn plan_committee<'a>(
        &self,
        queue: &'a [AnchoredBatch],
        level_zero_nonce: u64,
        nonce_for: impl Fn(Range<u64>) -> Option<u64>,
    ) -> Result<Option<CustodySpanJob<'a>>, String> {
        self.plan_if(queue, |r| {
            if r.end - r.start == 1 {
                return Some(Schedule::Committee(level_zero_nonce));
            }
            (r.end - r.start).is_power_of_two().then_some(())?;
            nonce_for(r).map(Schedule::Committee)
        })
    }

    fn plan_if<'a>(
        &self,
        queue: &'a [AnchoredBatch],
        schedule_for: impl Fn(Range<u64>) -> Option<Schedule>,
    ) -> Result<Option<CustodySpanJob<'a>>, String> {
        if queue.is_empty() {
            return Ok(None);
        }
        let inst = custody::opening(&self.vault, self.chain).instance();
        let mut told = Told {
            inst,
            pre: self.pre,
            post: self.pre,
            acts: 0,
            claims: vec![],
            deposits: vec![],
            exits: vec![],
        };
        let mut plan = told.plan();
        let (mut seq, mut post, mut acts) = (self.first, self.pre, 0u64);
        let (mut inbox, mut tip, mut slot, mut total) = (self.inbox, self.previous, 0, 0u64);
        let mut chosen = None;
        for (i, b) in queue.iter().take(Self::MAX_BATCHES).enumerate() {
            let t = &b.closed;
            if b.seq != seq
                || b.epoch != self.epoch
                || t.inst != inst
                || t.pre != post
                || !t.claims.is_empty()
                || t.deposits.len() != b.records.len()
            {
                break;
            }
            let Some(next_seq) = seq.checked_add(1) else { break };
            let Some(next_acts) = acts.checked_add(t.acts).filter(|n| *n < 1 << 48) else {
                break;
            };
            // The shared FoldPlan accounts for the keys, terminals, all
            // crossing blocks and the smaller recursive room's exit limit.
            let Some(next_plan) = plan.then(t) else { break };
            let Some(next_total) = t
                .exits
                .iter()
                .map(custody::leaf_of)
                .filter(|e| e.mint == [0; 32])
                .try_fold(total, |n, e| n.checked_add(e.amount))
            else {
                break;
            };
            let mut entries = b.records.iter().zip(&t.deposits);
            if !entries.all(|(r, x)| {
                if r.seq != inbox || r.posted_slot > b.ref_slot || custody::crossing_of(r) != *x {
                    return false;
                }
                let Some(next) = inbox.checked_add(1) else { return false };
                tip = vault::inbox_chain_link_v3(
                    &HostKeccak256,
                    &tip,
                    r.seq,
                    r.posted_slot,
                    &r.mint,
                    r.amount,
                    &r.refund_to,
                    &r.l2_recipient,
                    r.kind,
                    r.decimals,
                    &r.payload_hash,
                );
                inbox = next;
                tip == r.chain
            }) {
                break;
            }
            (seq, post, acts, plan, total) = (next_seq, t.post, next_acts, next_plan, next_total);
            slot = slot.max(b.ref_slot);
            if let Some(schedule) = schedule_for(self.first..seq) {
                chosen = Some((i + 1, seq, post, acts, total, inbox, tip, slot, schedule));
            }
            if b.rotation != [0; 32] {
                break;
            }
        }
        let Some((n, end, post, acts, total, inbox, tip, slot, schedule)) = chosen else {
            return Err("no admissible custody prefix at the current vault head".into());
        };
        let batches = &queue[..n];
        told.post = post;
        told.acts = acts;
        for b in batches {
            told.deposits.extend_from_slice(&b.closed.deposits);
            told.exits.extend_from_slice(&b.closed.exits);
        }
        let exits: Vec<_> = told.exits.iter().map(custody::leaf_of).collect();
        if exits.len() > vault::MAX_EXITS_V3 {
            return Err("custody exit limit".into());
        }
        let statement = SettleStatementV3 {
            instance_id: self.vault,
            pre_root: bytes(&self.pre),
            post_root: bytes(&post),
            next_committee_or_enc_update: batches[n - 1].rotation,
            exits_merkle_root: vault::exit_v3_root(&HostKeccak256, &self.vault, &exits),
            exits_count: u32::try_from(exits.len()).map_err(|_| "exit count overflow")?,
            exits_sol_total: total,
            proved_committee_root: self.committee,
            consumed_inbox_chain: if inbox == self.inbox { [0; 32] } else { tip },
            consumed_to: inbox,
            l1_ref_slot: slot,
        };
        // Level zero already signed the single batch's own data root.
        let data = if n == 1 {
            batches[0].data
        } else {
            let roots: Vec<_> = batches.iter().map(|b| super::shielded_note::words(&b.data)).collect();
            bytes(&super::step::chain(&roots))
        };
        Ok(Some(CustodySpanJob {
            batches,
            end,
            schedule,
            registry: self.registry,
            batch_circuit: self.batch_circuit,
            statement,
            data,
            told,
        }))
    }
}

impl CustodySpanJob<'_> {
    pub fn range(&self) -> Range<u64> {
        self.batches[0].seq..self.end
    }
    pub fn statement(&self) -> &SettleStatementV3 {
        &self.statement
    }
    pub fn closed(&self) -> &Told {
        &self.told
    }
    pub fn data(&self) -> Hash {
        self.data
    }
    pub fn batches(&self) -> &[AnchoredBatch] {
        self.batches
    }

    pub fn nonce(&self) -> Option<u64> {
        match self.schedule {
            Schedule::ProofOnly => None,
            Schedule::Committee(n) => Some(n),
        }
    }

    pub fn work(&self, maker: impl Fn(&Work) -> Option<Hash>) -> Result<SettlerPay, String> {
        SettlerPay::attribute(self.range(), maker)
    }

    /// Read each remote worker's wire proof against the locally expected
    /// statement. Internal nodes are actual registered two-child FoldBooks.
    /// Supply fresh entropy for every merge. The result still needs the
    /// custody book's inbox, outbox and approval checks.
    pub fn fold_closed(
        &self,
        keys: &Keys,
        worker: impl Fn(&AnchoredBatch) -> Result<Vec<u8>, String> + Sync,
        entropy: impl Fn() -> [u8; 32] + Sync,
    ) -> Result<FoldedCustodySpan<'_>, String> {
        if keys.digest() != self.registry || crate::checked::is_deferring() {
            return Err("wrong registry or deferred custody verification".into());
        }
        let read = |wire: &[u8], expected: &Told| {
            let child = Child::read(wire, keys, expected).ok_or("invalid registered child")?;
            child.holds()?;
            Ok::<_, String>(child)
        };
        let root = reduce(
            self.range(),
            &|i| {
                let b = &self.batches[(i - self.batches[0].seq) as usize];
                read(&worker(b)?, &b.closed)
            },
            &|a, b| {
                fold_book()
                    .prove_child(&self.told.inst, keys, &[&a, &b], entropy())
                    .map_err(|e| format!("custody child fold: {e:?}"))
            },
        )?;
        let child = if self.batches.len() == 1 {
            root
        } else {
            read(&root.to_bytes(), &self.told)?
        };
        Ok(FoldedCustodySpan { job: self, child })
    }
}

/// No public constructor. A child was checked against the exact empty-claim
/// statement of this prefix, including both crossing lists and registry.
pub struct FoldedCustodySpan<'a> {
    job: &'a CustodySpanJob<'a>,
    child: Child,
}

impl FoldedCustodySpan<'_> {
    pub fn child(&self) -> &Child {
        &self.child
    }

    /// A proof of `wired_decider.so`, which no network vault takes. Frame::bytes is
    /// the statement alone. The L1 counter is not the L2 job sequence.
    pub fn wired_frame(&self, key: &WiredProverKey, approval: &custody::Approval) -> Result<[u8; 256], String> {
        let job = self.job;
        if key.key_id != job.batch_circuit || job.batch_circuit == [0; 32] {
            return Err("SSQBWIR1 key does not match the vault pin".into());
        }
        if job.nonce() != Some(approval.nonce) || job.statement.proved_committee_root == [0; 32] {
            return Err("not a scheduled committee span or nonce".into());
        }
        let word = super::step::approval::settlement_word(&job.statement, &job.data, approval.nonce, &job.told.inst);
        approval.check(&job.statement.proved_committee_root, &word)?;
        Ok(job.statement.to_bytes())
    }

    /// Same pinned host decision as the runtime. The registered circuit must
    /// implement custodySpanBook. Its private assignment is circuit-specific
    /// and must come from that book's execution, never a summary or demo key.
    pub fn prove_wired(
        &self,
        key: &WiredProverKey,
        approval: &custody::Approval,
        witness: impl FnOnce(
            &CustodySpanJob<'_>,
            &Child,
            &custody::Approval,
        ) -> Result<Vec<dsig_solana_wire::field::Ext3>, String>,
    ) -> Result<Vec<u8>, String> {
        use sha2::{Digest as _, Sha256};
        let frame = self.wired_frame(key, approval)?;
        let values = witness(self.job, &self.child, approval)?;
        key.prove(|msg| Sha256::digest(msg).into(), &frame, &values)
            .map_err(|e| format!("SSQBWIR1 custody proof: {e:?}"))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solana_squared::global_nullifiers::GlobalArchive;

    fn hash(i: u64) -> Hash {
        bytes(&[i, 0, 0, 0])
    }

    #[test]
    fn one_block_wire_vector() {
        let mut children: [Hash; 4] = std::array::from_fn(|i| std::array::from_fn(|j| (32 * i + j) as u8));
        let state = Drgqn5kQuadHash::block(&children);
        assert_eq!(state[0], 0x004b354e51475244);
        assert_eq!(state[16], 0x817f7e7d7c7b7a79);
        assert_eq!(state[17..], [0; 8]);
        let kat = bytes(&[
            0x52c865927d6fa47f,
            0xf435b3f0c9c8a89e,
            0x4aa320ea02a7d102,
            0xc507f2d565d9a604,
        ]);
        assert_eq!(Drgqn5kQuadHash::hash(&children), kat);
        // Independent existing EVM path, including every cross-lane seam.
        for i in 0..128 {
            children[i / 32][i % 32] ^= 0x80;
            let got = Drgqn5kQuadHash::hash(&children);
            assert_ne!(got, kat);
            assert_eq!(got, dreggference_wire::pool5_joinsplit_evm::evm_quad_node(&children));
            children[i / 32][i % 32] ^= 0x80;
        }
    }

    const SCOPE: Pool5Scope = Pool5Scope {
        instance: [1; 4],
        account: [2; 50],
        key_digest: [3; 50],
        receiver: SpendReceiver::Machine,
    };

    // This isolates receipt composition from making 64 proofs. The workers
    // replay their own actual sorted-gap openings and all three appends.
    #[test]
    fn parallel_64_spends_match_sequential_view() {
        let mut view = View::new();
        let mut archive = GlobalArchive::new();
        view.add([hash(900)]).unwrap();
        view.close();
        let first = Boundary::of(SCOPE, 17, &view);
        let mut inputs = vec![];
        let mut expected = vec![];
        for i in 0..64 {
            let nfs = [hash(64 - i), hash(i + 65)];
            let openings = nfs.map(|n| archive.insert(&n).unwrap());
            let cms = std::array::from_fn::<_, 3, _>(|k| hash(1000 + 3 * i + k as u64));
            let anchor = if i % 3 == 0 {
                view.anchors[0]
            } else {
                *view.anchors.last().unwrap()
            };
            inputs.push((view.clone(), nfs, openings.clone(), cms, anchor));
            view.spend(&nfs, &openings).unwrap();
            view.add(cms).unwrap();
            view.close();
            expected.extend(nfs);
        }
        assert_eq!(archive.commitment(), view.nullifiers.commitment());
        let worker = |j: u64| {
            let (before, nfs, openings, cms, anchor) = &inputs[(j - 17) as usize];
            let mut next = before.clone();
            next.spend(nfs, openings)?;
            next.add(*cms)?;
            next.close();
            Ok(Pool5LeafSummary {
                pre: Boundary::of(SCOPE, j, before),
                post: Boundary::of(SCOPE, j + 1, &next),
                req_anchor: *anchor,
                new_root: next.notes.root(),
                nfs: *nfs,
                totals: Totals::debits([-7, 0], 2)?,
            })
        };
        let root = Pool5TreeAccumulator::parallel(&first, 81, worker).unwrap();
        expected.sort_unstable();
        assert_eq!(root.before(), &first);
        assert_eq!(root.after(), &Boundary::of(SCOPE, 81, &view));
        assert_eq!(root.after().next, 193);
        assert_eq!(root.nullifiers(), expected.as_slice());
        assert_eq!(
            root.totals(),
            Totals {
                native: 448,
                token: 0,
                fee: 128
            }
        );
        let left = Pool5TreeAccumulator::parallel(&first, 39, worker).unwrap();
        let right = Pool5TreeAccumulator::parallel(left.after(), 81, worker).unwrap();
        assert_eq!(left.join(right).unwrap(), root);
    }

    #[test]
    fn recursive_spend_binds_the_actual_view_and_receiver() {
        use crate::solana_squared::{
            Delta, NATIVE,
            shielded_amm::ShieldedKey,
            shielded_note::{Owned, Spending, exit_binding, owner_of, scope},
            step::{tx_of, wide},
        };
        use dreggference_wire::pool5::{DrgPool5Note, POOL5_QUAD_DEPTH, SparsePool5Tree};
        use dsig_solana_wire::ledger_run::Crossing;

        let (inst, account, to, salt) = ([1; 4], [2; 4], [3; 4], [4; 4]);
        let key = ShieldedKey {
            asset: 7,
            pool: [8; 50],
            slack: [0; 2],
            floor: 1,
            epoch_slots: 10,
            out: None,
        };
        let pins = Pool5Scope {
            instance: inst,
            account: wide(&account),
            key_digest: key.digest(),
            receiver: SpendReceiver::Machine,
        };
        let (sk, guard) = ([1; 32], [2; 32]);
        let note = |n, salt| DrgPool5Note::standard([0; 32], n, owner_of(&sk, &guard), [salt; 24]);
        let owned = Owned {
            key: sk,
            guard,
            note: note(1000, 5),
        };
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        let (idx, _) = tree.insert(owned.note.commitment()).unwrap();
        let mut before = View::new();
        before.add([owned.note.commitment()]).unwrap();
        before.close();
        let pool = scope(&inst, &account);
        let binding = exit_binding(&pool, &to, 390, 10);
        let spend = Spending::new(
            pool,
            binding,
            &owned,
            idx,
            &tree,
            [note(600, 7), note(0, 8), note(0, 9)],
            400,
        )
        .unwrap()
        .prove_machine([6; 32])
        .unwrap();
        let mut archive = GlobalArchive::new();
        let routed = spend.nullifiers.map(|nf| archive.insert(&nf).unwrap()).to_vec();
        let mut after = before.clone();
        after.spend(&spend.nullifiers, &routed).unwrap();
        after.add(spend.made).unwrap();
        after.close();
        let tx = tx_of(&salt, &[Crossing::value(to, 390)], std::iter::once(account));
        let mut st = LegStatement {
            tx: wide(&tx),
            key: wide(&account),
            nonce: 0,
            slot: 1,
            before: wide(&before.commitment()),
            after: wide(&after.commitment()),
            deltas: vec![Delta {
                asset: NATIVE,
                delta: -400,
            }],
        };
        let leg = ShieldedLeg {
            key,
            before,
            op: Op::Exit {
                spend: Box::new(spend),
                to,
                lamports: 390,
                fee: 10,
                salt,
            },
            routed,
        };
        let leaf = Pool5LeafSummary::verify(pins, 0, &leg, &st).unwrap();
        assert_eq!(leaf.indices(), 1..4);
        assert_eq!(
            leaf.totals,
            Totals {
                native: 400,
                token: 0,
                fee: 10
            }
        );
        assert_eq!(leaf.post, Boundary::of(pins, 1, &after));
        // Ordinary accounts still reject machine proofs. A statement cannot
        // smuggle a different committed post-state through the tree adapter.
        assert!(
            leg.verify(
                &inst,
                &st,
                &fission::Book::default(),
                dsig_binfield::BinZkProfile::Everyday80
            )
            .is_err()
        );
        st.after[0] ^= 1;
        assert!(Pool5LeafSummary::verify(pins, 0, &leg, &st).is_err());
    }

    fn fixture(n: u64) -> Vec<Pool5LeafSummary> {
        let mut pre = Boundary {
            scope: SCOPE,
            at_leg: 0,
            next: 0,
            state: [9; 4],
            anchors: vec![hash(1)],
        };
        (0..n)
            .map(|i| {
                let mut anchors = pre.anchors.clone();
                anchors.push(hash(2 + i));
                anchors.drain(..anchors.len().saturating_sub(ANCHORS));
                let post = Boundary {
                    scope: SCOPE,
                    at_leg: i + 1,
                    next: 3 * i + 3,
                    state: [10 + i; 4],
                    anchors,
                };
                let leaf = Pool5LeafSummary {
                    pre: pre.clone(),
                    post: post.clone(),
                    req_anchor: hash(i + 1),
                    new_root: hash(i + 2),
                    nfs: [hash(2 * i + 1), hash(2 * i + 2)],
                    totals: Totals::default(),
                };
                pre = post;
                leaf
            })
            .collect()
    }

    fn fold(leaves: &[Pool5LeafSummary]) -> Result<Pool5TreeAccumulator, String> {
        Pool5TreeAccumulator::parallel(&leaves[0].pre, leaves.len() as u64, |i| Ok(leaves[i as usize].clone()))
    }

    #[test]
    fn double_spend_across_subtrees_and_inside_one_leaf() {
        let mut v = fixture(8);
        v[7].nfs[0] = v[0].nfs[1];
        assert!(Pool5TreeAccumulator::leaf(v[7].clone()).is_ok());
        assert_eq!(fold(&v).unwrap_err(), "intra-tree double spend");
        v[7].nfs[1] = v[7].nfs[0];
        assert!(Pool5TreeAccumulator::leaf(v[7].clone()).is_err());
        let mut v = fixture(2);
        v[1].nfs[0] = v[0].nfs[0];
        assert_eq!(fold(&v).unwrap_err(), "intra-tree double spend");
    }

    #[test]
    fn arbitrary_bracketing_ring_expiry_gap_and_scope() {
        let mut v = fixture(3);
        v[2].req_anchor = hash(2); // produced in the left subtree, not its last root
        let one = |i: usize| Pool5TreeAccumulator::leaf(v[i].clone()).unwrap();
        let x = one(0).join(one(1)).unwrap().join(one(2)).unwrap();
        let y = one(0).join(one(1).join(one(2)).unwrap()).unwrap();
        assert_eq!(x, y);
        for bad in [[0; 32], hash(4)] {
            v[2].req_anchor = bad;
            assert!(fold(&v).is_err());
        }
        let mut v = fixture(3);
        v[1].pre.next += 1;
        v[1].post.next += 1;
        assert!(fold(&v).is_err());
        let mut v = fixture(3);
        v[1].pre.scope.instance = [99; 4];
        v[1].post.scope = v[1].pre.scope;
        assert!(fold(&v).is_err());
        let mut v = fixture(3);
        v[1].pre.anchors[0] = hash(44);
        v[1].post.anchors[0] = hash(44);
        v[1].req_anchor = hash(44);
        assert!(fold(&v).is_err());
        let mut v = fixture(257);
        // Oldest anchor survives for exactly 256 legs. Correct ordering
        // of a pair of tags above 255 is byte-lexicographic too.
        for l in &mut v {
            l.nfs.sort_unstable();
        }
        v[255].req_anchor = hash(1);
        assert!(fold(&v).is_ok());
        v[256].req_anchor = hash(1);
        assert!(fold(&v).is_err());
    }

    #[test]
    fn checked_values_and_no_signed_cancellation() {
        assert!(Totals::debits([i64::MIN, 0], 0).is_err());
        assert!(Totals::debits([1, 0], 0).is_err());
        assert!(Totals::debits([-1, -1], 0).is_err());
        assert!(Totals::debits([-1, 0], 2).is_err());
        for token in [false, true] {
            let mut v = fixture(6);
            let debit = |n| {
                if token {
                    Totals {
                        native: 0,
                        token: n,
                        fee: 0,
                    }
                } else {
                    Totals {
                        native: n,
                        token: 0,
                        fee: n,
                    }
                }
            };
            for l in &mut v[..4] {
                l.totals = debit(LIMIT - 1);
            }
            v[4].totals = debit(3);
            assert_eq!(fold(&v).unwrap().totals(), debit(u64::MAX));
            v[5].totals = debit(1);
            assert!(fold(&v).is_err());
        }
        let fee = |fee| Totals {
            fee,
            ..Totals::default()
        };
        assert!(fee(u64::MAX).then(fee(1)).is_err());
    }

    fn queue(n: u64) -> (SpanBatchCoalescer, Vec<AnchoredBatch>) {
        let head = SpanBatchCoalescer {
            vault: hash(9),
            chain: [7; 50],
            committee: hash(10),
            epoch: 3,
            first: 5,
            pre: [5; 4],
            inbox: 19,
            previous: hash(11),
            registry: [11; 4],
            batch_circuit: hash(12),
        };
        let inst = custody::opening(&head.vault, head.chain).instance();
        let queue = (5..5 + n)
            .map(|seq| AnchoredBatch {
                seq,
                epoch: 3,
                closed: Told {
                    inst,
                    pre: [seq; 4],
                    post: [seq + 1; 4],
                    acts: 2,
                    claims: vec![],
                    deposits: vec![],
                    exits: vec![],
                },
                records: vec![],
                ref_slot: seq + 100,
                rotation: [0; 32],
                data: hash(seq),
            })
            .collect();
        (head, queue)
    }

    #[test]
    fn coalesces_one_through_64_batches_and_pays_once() {
        let (head, q) = queue(65);
        assert!(head.plan(&[]).unwrap().is_none());
        for n in 1..=65 {
            let job = head.plan(&q[..n]).unwrap().unwrap();
            let end = 5 + n.min(64) as u64;
            assert_eq!(job.range(), 5..end);
            assert_eq!(job.closed().acts, 2 * (end - 5));
            assert_eq!(job.statement().post_root, bytes(&[end; 4]));
            assert_eq!(job.statement().l1_ref_slot, 99 + end);
            assert_eq!(job.statement().to_bytes().len(), 256);
            assert_eq!(job.statement().consumed_inbox_chain, [0; 32]);
            if n == 1 {
                assert_eq!(job.data(), q[0].data);
            }
            let pay = job
                .work(|job| {
                    Some(hash(match job {
                        Work::Child(_) => 1,
                        Work::Fold { .. } => 2,
                        Work::Root(_) => 3,
                    }))
                })
                .unwrap();
            assert_eq!(pay.0[&hash(1)], 2 * (end - 5));
            assert_eq!(pay.0.get(&hash(2)).copied().unwrap_or_default(), 8 * (end - 6));
            assert_eq!(pay.0[&hash(3)], 8);
            assert_eq!(pay.0.values().sum::<u64>(), 10 * (end - 5));
            assert!(job.work(|_| None).is_err());
        }
        assert_eq!(
            head.plan_committee(&q[..50], 99, |r| Some(r.end))
                .unwrap()
                .unwrap()
                .range(),
            5..37
        );
        assert_eq!(
            head.plan_committee(&q, 99, |r| (r.end <= 21).then_some(r.end))
                .unwrap()
                .unwrap()
                .range(),
            5..21
        );
        assert_eq!(
            head.plan_committee(&q, 99, |r| Some(r.end)).unwrap().unwrap().range(),
            5..69
        );
        let fallback = head.plan_committee(&q, 99, |_| None).unwrap().unwrap();
        assert_eq!(fallback.range(), 5..6);
        assert_eq!(fallback.nonce(), Some(99));
        assert_eq!(fallback.data(), q[0].data);
        let single = head
            .plan_committee(&q[..1], 99, |_| panic!("already signed"))
            .unwrap()
            .unwrap();
        assert_eq!(single.statement(), fallback.statement());
        assert_eq!(
            head.plan_committee(&q[..50], 99, |r| Some(r.end))
                .unwrap()
                .unwrap()
                .nonce(),
            Some(37)
        );
        assert_eq!(head.plan(&q[..50]).unwrap().unwrap().nonce(), None);
        assert_eq!(split(5..69), Some(64));
        assert_eq!(split(u64::MAX - 2..u64::MAX), Some(u64::MAX - 1));
    }

    #[test]
    fn never_skip_a_broken_prefix_or_cross_a_rotation() {
        let (mut head, mut q) = queue(8);
        q[5].closed.pre = [0; 4];
        assert_eq!(head.plan(&q).unwrap().unwrap().range(), 5..10);
        q[4].epoch += 1;
        assert_eq!(head.plan(&q).unwrap().unwrap().range(), 5..9);
        q[3].seq += 1;
        assert_eq!(head.plan(&q).unwrap().unwrap().range(), 5..8);
        q[1].rotation = hash(90);
        let job = head.plan(&q).unwrap().unwrap();
        assert_eq!(job.range(), 5..7);
        assert_eq!(job.statement().next_committee_or_enc_update, hash(90));
        q[0].closed.claims.push([3; 4]);
        assert!(head.plan(&q).is_err());
        q[0].closed.claims.clear();
        q[0].closed.acts = 1 << 48;
        assert!(head.plan(&q).is_err());
        q[0].closed.acts -= 1;
        assert_eq!(head.plan(&q).unwrap().unwrap().range(), 5..6);
        head.first = u64::MAX;
        q[0].seq = head.first;
        assert!(head.plan(&q).is_err());
    }

    /// Real transparent proofs. Separate heavy gate, never part of the
    /// cheap all-width queue sweep.
    #[test]
    #[ignore = "two registered child proofs and one recursive fold"]
    fn two_registered_children_feed_one_custody_job() {
        use crate::solana_squared::step::{Batch, Ledger};
        let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm/verifier");
        let keys = Keys::read(&dir).unwrap();
        let (mut head, mut q) = queue(2);
        let mut ledger = Ledger::genesis(vec![], &[]).unwrap();
        head.pre = ledger.root();
        head.registry = keys.digest();
        let mut tapes = vec![];
        for b in &mut q {
            let mut batch = Batch::new(b.closed.inst, &ledger);
            batch.tick();
            ledger = batch.ledger().clone();
            let tape = batch.proving_tape();
            b.closed = tape.told().unwrap();
            tapes.push(tape);
        }
        let job = head.plan(&q).unwrap().unwrap();
        let root = job
            .fold_closed(
                &keys,
                |b| {
                    let i = (b.seq - head.first) as usize;
                    tapes[i]
                        .prove_child("small", [1 + i as u8; 32])
                        .map(|child| child.to_bytes())
                        .map_err(|e| format!("{e:?}"))
                },
                || [3; 32],
            )
            .unwrap();
        let root = root.child();
        assert!(root.claims.is_empty());
        assert_eq!(root.statement().pre_root, head.pre);
        assert_eq!(root.statement().settled_root, ledger.root());
        assert_eq!(bytes(&root.statement().settled_root), job.statement().post_root);
        assert_eq!(root.statement().outs[0], job.closed().acts);
        // A producer cannot use the joined statement for either child.
        let wire = root.to_bytes();
        assert!(job.fold_closed(&keys, |_| Ok(wire.clone()), || [4; 32]).is_err());
    }

    #[test]
    fn inbox_exit_and_ordered_data_are_part_of_the_frame() {
        use dsig_solana_wire::ledger_run::Crossing;
        let (head, mut q) = queue(3);
        let mut r = InboxRecordV3 {
            seq: head.inbox,
            posted_slot: 33,
            mint: [0; 32],
            amount: 17,
            refund_to: hash(88),
            l2_recipient: hash(7),
            kind: 0,
            decimals: 0,
            payload_hash: [0; 32],
            chain: [0; 32],
        };
        r.chain = vault::inbox_chain_link_v3(
            &HostKeccak256,
            &head.previous,
            r.seq,
            r.posted_slot,
            &r.mint,
            r.amount,
            &r.refund_to,
            &r.l2_recipient,
            r.kind,
            r.decimals,
            &r.payload_hash,
        );
        q[1].records.push(r);
        q[1].closed.deposits.push(custody::crossing_of(&r));
        q[0].closed.exits.push(Crossing::value([2; 4], 4));
        q[2].closed.exits.push(Crossing::value([3; 4], 7));
        let job = head.plan(&q).unwrap().unwrap();
        let s = *job.statement();
        assert_eq!((s.consumed_to, s.consumed_inbox_chain), (20, r.chain));
        assert_eq!((s.exits_count, s.exits_sol_total), (2, 11));
        let data = job.data();
        q[1].data = hash(44);
        assert_ne!(head.plan(&q).unwrap().unwrap().data(), data);
        q[2].closed.exits[0].n = u64::MAX;
        assert_eq!(head.plan(&q).unwrap().unwrap().range(), 5..7);
        q[1].records[0].chain = [0; 32];
        assert_eq!(head.plan(&q).unwrap().unwrap().range(), 5..6);
    }
}
