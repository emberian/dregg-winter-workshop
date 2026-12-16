// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Opt-in transparent settlement of a short Pool5 lease. Unlike opcode 102,
//! the funding position, asset, terms, tick and both output openings are public.
//! Use fresh owner roots, seed material and salt for each reservation. Never
//! fund a second copy or use the PayWord seed in another payment protocol.
//!
//! The payer reveals cumulative PayWords. The worker commits one independent
//! lock per possible final tick. Only after freezing service does it open
//! exactly one lock. Every holder of that packet can close at that tick.
//! Timeouts open a separate buyer lock. Both paths burn the same marker.
//! No owner spending key is used in either close.
//!
//! The distinct nonzero app tag excludes standard Spend/JoinSplit/consolidate.
//! PayWord reconstructs its own tag and owner. CoReceipt uses a separately
//! derived owner and the program derives its tag from the order terms.
//! This relies on the pinned circuits enforcing those input rules, and hash
//! collision resistance, just like the other typed instruments.

use crate::{
    anon_pool::PoolNullifierRecord,
    pool5::{DrgPool5Note, POOL5_QUAD_DEPTH},
    pool5_payword::{payword_chain_ts12, Pool5PayWordChannelTerms as Terms},
    pool_spend::{quad_node_hash, QuadStep, POOL_HASH_DOMAIN},
    turboshake256,
};

pub const OP: u8 = 116;
type Digest = [u8; 32];
const ZERO: Digest = [0; 32];
const LEVELS: usize = 4;
const CAP: usize = 1 << LEVELS;
const PATH_LEN: usize = POOL5_QUAD_DEPTH * 96;

#[inline(never)]
fn hash(tag: &[u8], parts: &[&[u8]]) -> Digest {
    let mut b = [0; 135];
    let mut len = 0;
    for p in core::iter::once(&tag).chain(parts.iter()) {
        b[len..len + p.len()].copy_from_slice(p);
        len += p.len();
    }
    let mut result = ZERO;
    turboshake256(&b[..len], POOL_HASH_DOMAIN, &mut result);
    result
}

fn context(scope: &Digest, terms: &Terms, salt: &[u8; 24]) -> Digest {
    hash(b"DRGSHORT/ctx/1", &[scope, &terms.app_tag(), salt])
}

fn worker_key(ctx: &Digest, seed: &Digest, tick: u8) -> Digest {
    hash(b"DRGSHORT/worker/1", &[seed, ctx, &[tick]])
}
fn worker_leaf(key: &Digest) -> Digest {
    hash(b"DRGSHORT/lock/1", &[key])
}
fn parent(l: &Digest, r: &Digest) -> Digest {
    hash(b"DRGSHORT/node/1", &[l, r])
}
fn refund_key(ctx: &Digest, asset: &Digest, seed: &Digest) -> Digest {
    hash(b"DRGSHORT/buyer/1", &[seed, ctx, asset])
}
fn refund_lock(key: &Digest) -> Digest {
    hash(b"DRGSHORT/timeout/1", &[key])
}

/// A worker sends only this public commitment. It can regenerate every path
/// from the seed and agreed terms after a restart.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct WorkerLocks(Digest);

impl WorkerLocks {
    pub fn derive(scope: &Digest, terms: &Terms, salt: &[u8; 24], seed: &Digest) -> Self {
        Self::open(&context(scope, terms, salt), seed, 1).0
    }
    pub fn commitment(self) -> Digest {
        self.0
    }
    pub fn from_commitment(root: Digest) -> Self {
        Self(root)
    }

    fn open(ctx: &Digest, seed: &Digest, tick: u8) -> (Self, [Digest; LEVELS]) {
        let mut nodes: [Digest; CAP] =
            core::array::from_fn(|i| worker_leaf(&worker_key(ctx, seed, (i + 1) as u8)));
        let mut path = [ZERO; LEVELS];
        let mut pos = usize::from(tick - 1);
        for (level, sibling) in path.iter_mut().enumerate() {
            *sibling = nodes[pos ^ 1];
            for i in 0..(CAP >> (level + 1)) {
                nodes[i] = parent(&nodes[2 * i], &nodes[2 * i + 1]);
            }
            pos >>= 1;
        }
        (Self(nodes[0]), path)
    }
}

/// Enrollment data. The buyer uses new. The worker derives its own lock tree
/// and uses from_locks with the buyer's refund commitment. Both must compare
/// the resulting note to the same authenticated, backed and unspent deposit.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct ShortLease {
    scope: Digest,
    asset: Digest,
    terms: Terms,
    salt: [u8; 24],
    locks: WorkerLocks,
    refund: Digest,
    // Derived once on decode. Never accepted from the instruction.
    funding_cm: Digest,
}

impl ShortLease {
    pub fn new(
        scope: Digest,
        asset: Digest,
        terms: Terms,
        salt: [u8; 24],
        locks: &WorkerLocks,
        refund_secret: &Digest,
    ) -> Option<Self> {
        let key = refund_key(&context(&scope, &terms, &salt), &asset, refund_secret);
        Self::from_locks(scope, asset, terms, salt, locks, refund_lock(&key))
    }

    pub fn from_locks(
        scope: Digest,
        asset: Digest,
        terms: Terms,
        salt: [u8; 24],
        locks: &WorkerLocks,
        refund: Digest,
    ) -> Option<Self> {
        if !(1..=CAP as u64).contains(&terms.max_ticks)
            || terms.unit_price == 0
            || terms.expiry_slot == 0
            || terms.pay_root == ZERO
            || terms.payee_owner_root == ZERO
            || terms.payer_refund_owner_root == ZERO
            || scope == ZERO
            || locks.0 == ZERO
            || refund == ZERO
            || salt == [0; 24]
        {
            return None;
        }
        terms.unit_price.checked_mul(terms.max_ticks)?;
        let mut lease = Self {
            scope,
            asset,
            terms,
            salt,
            locks: *locks,
            refund,
            funding_cm: ZERO,
        };
        let note = lease.note();
        if note.is_standard() {
            return None;
        }
        lease.funding_cm = note.commitment();
        (lease.funding_cm != ZERO).then_some(lease)
    }

    pub fn terms(&self) -> &Terms {
        &self.terms
    }
    pub fn refund_lock(&self) -> Digest {
        self.refund
    }
    pub fn scope(&self) -> Digest {
        self.scope
    }
    fn ctx(&self) -> Digest {
        context(&self.scope, &self.terms, &self.salt)
    }

    pub fn note(&self) -> DrgPool5Note {
        DrgPool5Note {
            asset_id: self.asset,
            amount: self.terms.max_ticks * self.terms.unit_price,
            owner_root: hash(b"DRGSHORT/owner/1", &[&self.locks.0, &self.refund]),
            app_tag: hash(b"DRGSHORT/app/1", &[&self.ctx(), &self.asset]),
            salt: self.salt,
        }
    }

    pub fn nullifier(&self, index: u32) -> Digest {
        hash(
            b"DRGSHORT/nf/1",
            &[&self.scope, &self.funding_cm, &index.to_le_bytes()],
        )
    }

    /// Public reconstruction alone does not authenticate a particular close.
    /// Require a confirmed marker and the real append positions for that.
    pub fn outputs_at(&self, index: u32, tick: u8) -> Option<[Option<DrgPool5Note>; 2]> {
        let terms = self.terms;
        let paid = terms.unit_price.checked_mul(tick.into())?;
        let change = (terms.unit_price * terms.max_ticks).checked_sub(paid)?;
        let nf = self.nullifier(index);
        let output = |amount, owner, role| {
            let h = hash(b"DRGSHORT/output/1", &[&nf, &[tick, role]]);
            let mut salt = [0; 24];
            salt.copy_from_slice(&h[..24]);
            (amount != 0).then(|| DrgPool5Note::standard(self.asset, amount, owner, salt))
        };
        Some([
            output(paid, terms.payee_owner_root, 0),
            output(change, terms.payer_refund_owner_root, 1),
        ])
    }

    /// Irrevocable. Persist the selected close before giving it to a sponsor.
    /// Do not accept more work or expose another tick's worker opening.
    pub fn collect<'a>(
        &self,
        index: u32,
        path: &'a [QuadStep],
        tick: u8,
        tick_preimage: Digest,
        worker_seed: &Digest,
    ) -> Option<ShortClose<'a>> {
        if tick == 0 || u64::from(tick) > self.terms.max_ticks {
            return None;
        }
        let ctx = self.ctx();
        let (root, siblings) = WorkerLocks::open(&ctx, worker_seed, tick);
        if root != self.locks {
            return None;
        }
        let args = ShortClose {
            lease: *self,
            index,
            path: Path::Steps(path),
            tick,
            tick_preimage,
            worker_secret: worker_key(&ctx, worker_seed, tick),
            siblings,
        };
        args.check(&self.scope, 0)?;
        Some(args)
    }

    /// May be prepared offline. The chain enforces expiry and first close.
    pub fn refund<'a>(
        &self,
        index: u32,
        path: &'a [QuadStep],
        refund_secret: Digest,
    ) -> Option<ShortClose<'a>> {
        let args = ShortClose {
            lease: *self,
            index,
            path: Path::Steps(path),
            tick: 0,
            tick_preimage: refund_key(&self.ctx(), &self.asset, &refund_secret),
            worker_secret: ZERO,
            siblings: [ZERO; LEVELS],
        };
        args.check(&self.scope, self.terms.expiry_slot)?;
        Some(args)
    }
}

/// Only opcode 116 fills the final seven bytes of a Pool5 nullifier.
/// Untagged records still establish consumption, never an economic outcome.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShortReceipt {
    pub tick: u8,
    pub first_output: u32,
}

impl ShortReceipt {
    const START: usize = PoolNullifierRecord::LEN - 7;
    const TAG: [u8; 2] = [OP, 1];

    /// Extend the freshly initialized marker once, after all appends.
    pub fn attach(self, marker: &mut [u8]) -> Option<()> {
        let tail = marker.get_mut(Self::START..)?;
        if tail != [0; 7] || self.tick as usize > CAP || self.first_output == 0 {
            return None;
        }
        tail[..2].copy_from_slice(&Self::TAG);
        tail[2] = self.tick;
        tail[3..].copy_from_slice(&self.first_output.to_le_bytes());
        Some(())
    }

    /// Layout check only. The reader must pin owner, PDA, lease and tree.
    pub fn read(marker: &[u8]) -> Option<(PoolNullifierRecord, Self)> {
        let record = PoolNullifierRecord::unpack(marker)?;
        let tail = &marker[Self::START..];
        let tick = tail[2];
        let first_output = u32::from_le_bytes(tail[3..].try_into().ok()?);
        if tail[..2] != Self::TAG
            || tick as usize > CAP
            || first_output == 0
            || record.chan_nym != ZERO
            || record.channel_pda != ZERO
        {
            return None;
        }
        Some((record, Self { tick, first_output }))
    }
}

#[derive(Clone, Copy)]
enum Path<'a> {
    Steps(&'a [QuadStep]),
    Wire(&'a [u8]),
}

#[derive(Clone, Copy)]
pub struct ShortClose<'a> {
    pub lease: ShortLease,
    pub index: u32,
    pub tick: u8,
    /// Positive tick PayWord or, at tick zero, the timeout opening.
    pub tick_preimage: Digest,
    pub worker_secret: Digest,
    siblings: [Digest; LEVELS],
    path: Path<'a>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CheckedClose {
    pub pool_root: Digest,
    pub nullifier: Digest,
    pub payee: Digest,
    pub refund: Digest,
}

fn read<const N: usize>(body: &mut &[u8]) -> Option<[u8; N]> {
    let (a, b) = body.split_at_checked(N)?;
    *body = b;
    a.try_into().ok()
}

impl<'a> ShortClose<'a> {
    pub const BODY_LEN: usize = 272 + 4 + 1 + 64 + 32 * LEVELS + PATH_LEN;

    /// Decode the body after the opcode. Path positions are exclusively
    /// derived from the canonical 24-bit index, including on the SBF path.
    #[inline(never)]
    pub fn decode(mut b: &'a [u8]) -> Option<Self> {
        if b.len() != Self::BODY_LEN {
            return None;
        }
        let scope = read(&mut b)?;
        let asset = read(&mut b)?;
        let terms = Terms {
            pay_root: read(&mut b)?,
            max_ticks: u64::from_le_bytes(read(&mut b)?),
            unit_price: u64::from_le_bytes(read(&mut b)?),
            expiry_slot: u64::from_le_bytes(read(&mut b)?),
            payee_owner_root: read(&mut b)?,
            payer_refund_owner_root: read(&mut b)?,
        };
        let salt = read(&mut b)?;
        let locks = WorkerLocks(read(&mut b)?);
        let lease = ShortLease::from_locks(scope, asset, terms, salt, &locks, read(&mut b)?)?;
        let index = u32::from_le_bytes(read(&mut b)?);
        let [tick] = read(&mut b)?;
        let tick_preimage = read(&mut b)?;
        let worker_secret = read(&mut b)?;
        let mut siblings = [ZERO; LEVELS];
        for s in &mut siblings {
            *s = read(&mut b)?;
        }
        if b.len() != PATH_LEN {
            return None;
        }
        Some(Self {
            lease,
            index,
            tick,
            tick_preimage,
            worker_secret,
            siblings,
            path: Path::Wire(b),
        })
    }

    #[cfg(feature = "alloc")]
    pub fn encode_bytes(&self) -> alloc::vec::Vec<u8> {
        let l = &self.lease;
        let t = &l.terms;
        let mut b = alloc::vec::Vec::with_capacity(Self::BODY_LEN + 1);
        b.push(OP);
        b.extend(l.scope);
        b.extend(l.asset);
        b.extend(t.pay_root);
        b.extend(t.max_ticks.to_le_bytes());
        b.extend(t.unit_price.to_le_bytes());
        b.extend(t.expiry_slot.to_le_bytes());
        b.extend(t.payee_owner_root);
        b.extend(t.payer_refund_owner_root);
        b.extend(l.salt);
        b.extend(l.locks.0);
        b.extend(l.refund);
        b.extend(self.index.to_le_bytes());
        b.push(self.tick);
        b.extend(self.tick_preimage);
        b.extend(self.worker_secret);
        b.extend_from_slice(self.siblings.as_flattened());
        match self.path {
            Path::Wire(raw) => b.extend_from_slice(raw),
            Path::Steps(path) => {
                for step in path {
                    b.extend_from_slice(step.siblings.as_flattened());
                }
            }
        }
        b
    }

    #[inline(never)]
    fn root(&self) -> Option<Digest> {
        if self.index >= 1 << (2 * POOL5_QUAD_DEPTH) {
            return None;
        }
        let mut node = self.lease.funding_cm;
        for l in 0..POOL5_QUAD_DEPTH {
            let position = ((self.index >> (2 * l)) & 3) as u8;
            let step = match self.path {
                Path::Steps(steps) => {
                    if steps.len() != POOL5_QUAD_DEPTH || steps[l].position != position {
                        return None;
                    }
                    steps[l]
                }
                Path::Wire(raw) => {
                    let mut chunk = &raw[l * 96..][..96];
                    QuadStep {
                        position,
                        siblings: [read(&mut chunk)?, read(&mut chunk)?, read(&mut chunk)?],
                    }
                }
            };
            node = quad_node_hash(&step.children(&node));
        }
        Some(node)
    }

    /// Reattach a newer path for the same leaf. The caller must confirm the
    /// resulting root against the bank and the marker is still unspent.
    pub fn refresh<'b>(&self, path: &'b [QuadStep]) -> Option<ShortClose<'b>> {
        let args = ShortClose {
            path: Path::Steps(path),
            lease: self.lease,
            index: self.index,
            tick: self.tick,
            tick_preimage: self.tick_preimage,
            worker_secret: self.worker_secret,
            siblings: self.siblings,
        };
        args.root()?;
        Some(args)
    }

    /// Reconstruct both standard notes in append order. This alone grants
    /// no credit. Authenticate the close and actual output positions first.
    pub fn outputs(&self) -> Option<[Option<DrgPool5Note>; 2]> {
        self.lease.outputs_at(self.index, self.tick)
    }

    /// The host must still check root recognition, burn this marker and
    /// append each nonzero commitment atomically.
    #[inline(never)]
    pub fn check(&self, scope: &Digest, slot: u64) -> Option<CheckedClose> {
        let t = self.lease.terms;
        if scope != &self.lease.scope || u64::from(self.tick) > t.max_ticks {
            return None;
        }
        if self.tick == 0 {
            if slot < t.expiry_slot
                || self.worker_secret != ZERO
                || self.siblings != [ZERO; LEVELS]
                || refund_lock(&self.tick_preimage) != self.lease.refund
            {
                return None;
            }
        } else {
            if payword_chain_ts12(&t.chan_domain(), &self.tick_preimage, self.tick.into())
                != t.pay_root
            {
                return None;
            }
            let mut node = worker_leaf(&self.worker_secret);
            for (level, s) in self.siblings.iter().enumerate() {
                node = if ((self.tick - 1) >> level) & 1 == 0 {
                    parent(&node, s)
                } else {
                    parent(s, &node)
                };
            }
            if node != self.lease.locks.0 {
                return None;
            }
        }
        let [payee, refund] = self.outputs()?;
        let commitment = |note: Option<DrgPool5Note>| match note {
            None => Some(ZERO),
            Some(n) => {
                let cm = n.commitment();
                (cm != ZERO).then_some(cm)
            }
        };
        Some(CheckedClose {
            pool_root: self.root()?,
            nullifier: self.lease.nullifier(self.index),
            payee: commitment(payee)?,
            refund: commitment(refund)?,
        })
    }
}

#[cfg(all(test, feature = "alloc"))]
mod tests {
    use super::*;
    use crate::{pool5::SparsePool5Tree, pool5_payword::ShieldedPayWordPayer};

    const SCOPE: Digest = [11; 32];
    const ASSET: Digest = [12; 32];
    const BUYER: Digest = [13; 32];
    const WORKER: Digest = [14; 32];
    const SALT: [u8; 24] = [15; 24];

    fn fixture() -> (ShortLease, ShieldedPayWordPayer, SparsePool5Tree) {
        let payer =
            ShieldedPayWordPayer::new([16; 32], SCOPE, 16, 1000, 500, [17; 32], [18; 32]).unwrap();
        let t = *payer.terms();
        let locks = WorkerLocks::derive(&SCOPE, &t, &SALT, &WORKER);
        let buyer = ShortLease::new(
            SCOPE,
            ASSET,
            t,
            SALT,
            &WorkerLocks::from_commitment(locks.commitment()),
            &BUYER,
        )
        .unwrap();
        let worker =
            ShortLease::from_locks(SCOPE, ASSET, t, SALT, &locks, buyer.refund_lock()).unwrap();
        assert!(buyer == worker);
        let note = worker.note();
        assert!(!note.is_standard());
        assert_ne!(note.app_tag, t.app_tag());
        assert_ne!(note.owner_root, t.note_owner_root(&WORKER));
        assert_ne!(
            note.owner_root,
            crate::coreceipt_flash::coreceipt_note_owner_root(
                &crate::coreceipt_flash::coreceipt_fill_key(&note.app_tag, &WORKER),
                &t.payee_owner_root
            )
        );
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        tree.insert([19; 32]).unwrap();
        tree.insert(note.commitment()).unwrap();
        (worker, payer, tree)
    }

    #[test]
    fn worker_can_authorize_only_the_selected_row_even_if_buyer_has_every_tick() {
        let (lease, mut payer, tree) = fixture();
        let (path, root) = tree.opening(1).unwrap();
        let timeout = lease.refund(1, &path, BUYER).unwrap();
        assert!(timeout.check(&SCOPE, 499).is_none());
        assert!(lease.refund(1, &path, WORKER).is_none());
        let zero = timeout.check(&SCOPE, 500).unwrap();
        assert_eq!(zero.payee, ZERO);
        assert_eq!(zero.pool_root, root);
        assert_eq!(timeout.outputs().unwrap()[1].unwrap().amount, 16000);
        let mut rows = alloc::vec::Vec::new();
        for k in 1..=16u8 {
            let preimage = payer.issue_tick(u32::from(k)).unwrap().preimage;
            let args = lease.collect(1, &path, k, preimage, &WORKER).unwrap();
            let checked = args.check(&SCOPE, 501).unwrap();
            assert_eq!(checked.pool_root, root);
            assert_eq!(checked.nullifier, zero.nullifier);
            let [payment, refund] = args.outputs().unwrap();
            let paid = payment.unwrap();
            assert!(paid.is_standard());
            assert_eq!(paid.amount, 1000 * u64::from(k));
            assert_eq!(paid.amount + refund.map_or(0, |n| n.amount), 16000);
            assert_eq!(checked.refund == ZERO, k == 16);
            let bytes = args.encode_bytes();
            assert_eq!(bytes.len(), 1622);
            let decoded = ShortClose::decode(&bytes[1..]).unwrap();
            assert_eq!(decoded.encode_bytes(), bytes);
            assert_eq!(decoded.check(&SCOPE, 1), Some(checked));
            rows.push(args);
        }
        // A buyer knows every PayWord and might even learn every worker
        // authentication path. Only one worker opening has left custody.
        for row in &rows {
            for seen in &rows {
                let mut substitute = *row;
                substitute.worker_secret = seen.worker_secret;
                assert_eq!(
                    substitute.check(&SCOPE, 499).is_some(),
                    row.tick == seen.tick
                );
            }
        }
    }

    #[test]
    fn public_refresh_preserves_close_and_rejects_foreign_scope_or_index() {
        let (lease, mut payer, mut tree) = fixture();
        let (path, root) = tree.opening(1).unwrap();
        let args = lease
            .collect(1, &path, 5, payer.issue_tick(5).unwrap().preimage, &WORKER)
            .unwrap();
        let bytes = args.encode_bytes();
        let decoded = ShortClose::decode(&bytes[1..]).unwrap();
        let first = decoded.check(&SCOPE, 500).unwrap();
        assert_eq!(first.pool_root, root);
        tree.insert([20; 32]).unwrap();
        let (new_path, pool_root) = tree.opening(1).unwrap();
        assert_ne!(pool_root, root);
        assert_eq!(
            decoded.refresh(&new_path).unwrap().check(&SCOPE, 500),
            Some(CheckedClose { pool_root, ..first })
        );
        assert!(decoded.check(&ASSET, 500).is_none());
        assert!(decoded.refresh(&tree.opening(0).unwrap().0).is_none());
        assert!(ShortClose::decode(&bytes[2..]).is_none());
        assert!(ShortClose::decode(&bytes).is_none());
        let mut alias = decoded;
        alias.index += 1 << 24;
        assert!(alias.check(&SCOPE, 500).is_none());
        // Changes to public lease data must either fail outright or lead to
        // an unrecognized funding root. A malformed timeout has no ignored fields.
        for mut packet in [bytes, lease.refund(1, &path, BUYER).unwrap().encode_bytes()] {
            for off in [
                0, 32, 64, 96, 104, 112, 120, 152, 184, 208, 240, 272, 276, 277, 309, 341, 469,
                1620,
            ] {
                packet[off + 1] ^= 1;
                assert_ne!(
                    ShortClose::decode(&packet[1..])
                        .and_then(|a| a.check(&SCOPE, 500))
                        .map(|v| v.pool_root),
                    Some(root)
                );
                packet[off + 1] ^= 1;
            }
        }
    }
}
