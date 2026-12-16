//! Watch a funded inference lease independently of auction and wallet custody.
//!
//! The funding party enrolls the watcher with a private opening. A replacement
//! can receive just the encrypted watch slot and a separately authenticated
//! latest pin. The slot links the funded leaf and its nullifier, so keep it
//! private. It contains neither the opening, a live preimage nor a spend key.
//!
//! A watch schedules work. Only the ledger's proof-checked settlement consumes
//! the note. This local adapter requires an authenticated pool and clock,
//! including its nullifier set. It cannot establish remote finality.

use crate::dreggfi_router::{
    ChainDomain, ChainShieldedPool, DreggFiClientWallet, PayWordStatus, WalletPublicDescriptor,
};
use dreggference_wire::{
    pool5::{pool5_nullifier, DrgPool5Note, POOL5_QUAD_DEPTH},
    pool5_payword::{
        Pool5PayWordChannelTerms, ShieldedPayWordVerifier, POOL5_PAYWORD_DEFAULT_MAX_STEPS,
    },
    receipt::sha256,
};
use panzk_passkey::prf_custody::{seal_note_discovery, FaceIdPrfCustody, NoteDiscoveryEnvelope};
use zeroize::Zeroizing;

type Word = [u8; 32];
const MAGIC: &[u8; 8] = b"DRGWCH01";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WatchAction {
    Wait,
    /// Request the worker's proof for the cumulative amount before expiry.
    Collect {
        ticks: u32,
        amount: u64,
    },
    /// Only for a lease explicitly confirmed idle and at or past expiry.
    Refund {
        amount: u64,
    },
    /// No new observation since an uncertain submission. Do not send twice.
    Recheck,
    /// A worker still has a claim, but the payer may already be racing it.
    ExpiredClaim {
        ticks: u32,
        amount: u64,
    },
    /// The channel nullifier was consumed. Check wallet delivery separately.
    Closed,
}

/// Facts about the channel at an authenticated snapshot. An unspent
/// nullifier says nothing about packets still in flight. A consumed
/// nullifier on its own cannot identify the winning payout.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SettlementStatus {
    Unspent,
    ConsumedUnknown,
    /// Amounts from the payer's checked settlement history, including a
    /// possible timeout (zero ticks). This cannot identify a submitting peer.
    Applied {
        ticks: u64,
        paid: u64,
        refunded: u64,
        refund_spent: bool,
    },
}

/// Keep the original opening and payer authority on the wallet side.
/// These inputs never go into the watch slot or a delegate's ticket.
pub struct PayerEvidence<'a> {
    pub wallet: &'a DreggFiClientWallet,
    pub channel: &'a DrgPool5Note,
    pub secret: &'a [u8; 32],
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct Cursor {
    slot: u64,
    len: u32,
    root: Word,
    spent: u64,
}

impl Cursor {
    fn at(pool: &ChainShieldedPool, slot: u64) -> Self {
        Self {
            slot,
            len: pool.tree().len(),
            root: pool.current_root(),
            spent: pool.spent_nullifier_count() as u64,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Phase {
    Watching,
    Idle,
    Submitted,
    Retry,
    Closed,
}

pub struct ServiceWatch {
    scope: Word,
    terms: Pool5PayWordChannelTerms,
    index: u32,
    leaf: Word,
    nullifier: Word,
    ticks: u32,
    cursor: Cursor,
    phase: Phase,
}

impl ServiceWatch {
    /// Enroll a live, fully funded lease. Supply the independently agreed
    /// deployment, terms and typed note. A missed tick is not evidence of
    /// non-service. The watcher starts without permission to request a refund.
    pub fn new(
        pool: &ChainShieldedPool,
        expected_scope: Word,
        terms: Pool5PayWordChannelTerms,
        channel: &DrgPool5Note,
        index: u64,
        secret: &Word,
        slot: u64,
    ) -> Result<Self, String> {
        if pool.pool_scope() != expected_scope
            || pool.depth() != POOL5_QUAD_DEPTH
            || !matches!(pool.chain(), ChainDomain::Solana { .. })
            || !(1..=POOL5_PAYWORD_DEFAULT_MAX_STEPS as u64).contains(&terms.max_ticks)
            || terms.unit_price == 0
            || terms.unit_price.checked_mul(terms.max_ticks) != Some(channel.amount)
        {
            return Err("wrong pool or unfunded PayWord terms".into());
        }
        let leaf = pool
            .live_payword_leaf(&terms, channel, index, secret)
            .ok_or("missing, mismatched or spent lease")?;
        let nullifier = pool5_nullifier(&terms.channel_key(secret), &leaf, index, &expected_scope);
        Ok(Self {
            scope: expected_scope,
            terms,
            index: index.try_into().map_err(|_| "bad index")?,
            leaf,
            nullifier,
            ticks: 0,
            cursor: Cursor::at(pool, slot),
            phase: Phase::Watching,
        })
    }

    /// Record the latest verified worker frame. Verifying from the root costs
    /// at most 16 hashes and avoids retaining a payment word in a watch slot.
    pub fn accept(&mut self, frame: &[u8]) -> Result<(), String> {
        if self.phase == Phase::Closed {
            return Err("lease already closed".into());
        }
        let mut verifier =
            ShieldedPayWordVerifier::new(self.terms, self.scope, self.terms.max_ticks as u32)
                .map_err(|_| "invalid lease")?;
        let ticks = verifier
            .verify_wire_tick(frame)
            .map_err(|_| "invalid worker payment")?;
        if ticks < self.ticks {
            return Err("stale worker payment".into());
        }
        // A late, valid frame overrides even a prior idle declaration. If
        // submission is already uncertain, continue to require a fresh
        // observation before doing anything else. This cannot recall a
        // transaction that was already sent.
        if self.phase == Phase::Idle {
            self.phase = Phase::Watching;
        }
        self.ticks = ticks;
        Ok(())
    }

    /// Policy input from a controller that has stopped service and checked
    /// both histories. Never infer this from a timeout, missing journal or
    /// absent worker. Refuse to discard an earned payment.
    pub fn confirm_idle(&mut self) -> Result<(), String> {
        if self.ticks != 0 || self.phase != Phase::Watching {
            return Err("cannot mark an earned or closing lease idle".into());
        }
        self.phase = Phase::Idle;
        Ok(())
    }

    /// While generation continues, leave room for more tokens until the
    /// capacity or the locally chosen submission window is reached. An
    /// outstanding attempt still requires reconciliation. After disconnect
    /// call `plan` directly for the latest earned amount.
    pub fn while_serving(
        &mut self,
        pool: &ChainShieldedPool,
        slot: u64,
        lead_slots: u64,
    ) -> Result<WatchAction, String> {
        if lead_slots == 0 {
            return Err("need time to submit before expiry".into());
        }
        let action = self.plan(pool, slot)?;
        if self.phase == Phase::Watching
            && u64::from(self.ticks) < self.terms.max_ticks
            && slot.saturating_add(lead_slots) < self.terms.expiry_slot
        {
            return Ok(WatchAction::Wait);
        }
        Ok(action)
    }

    /// Reconcile after any transport outcome, including lost replies. A new
    /// root alone is never confirmation. Verify the old prefix even after it
    /// ages out of the live root ring, and recheck the channel nullifier.
    pub fn plan(&mut self, pool: &ChainShieldedPool, slot: u64) -> Result<WatchAction, String> {
        let cursor = Cursor::at(pool, slot);
        let consumed = pool.is_nullifier_spent(&self.nullifier);
        if pool.pool_scope() != self.scope
            || pool.depth() != POOL5_QUAD_DEPTH
            || pool.leaf_commitment(self.index.into()) != Some(self.leaf)
            || cursor.slot < self.cursor.slot
            || cursor.spent < self.cursor.spent
            || cursor.len < self.cursor.len
            || (self.phase == Phase::Closed && !consumed)
        {
            return Err("wrong lease or regressed ledger snapshot".into());
        }
        if cursor.root != self.cursor.root {
            let (_, prefix) = pool
                .tree()
                .opening_at(self.index, self.cursor.len)
                .ok_or("missing previous snapshot")?;
            if prefix != self.cursor.root {
                return Err("funding history diverged".into());
            }
        }
        if consumed {
            self.phase = Phase::Closed;
        } else if self.phase == Phase::Submitted {
            if self.cursor == cursor {
                return Ok(WatchAction::Recheck);
            }
            self.phase = Phase::Retry;
        }
        self.cursor = cursor;
        if self.phase == Phase::Closed {
            return Ok(WatchAction::Closed);
        }
        let ticks = self.ticks;
        let amount = u64::from(ticks) * self.terms.unit_price;
        if ticks != 0 {
            return Ok(if slot < self.terms.expiry_slot {
                WatchAction::Collect { ticks, amount }
            } else {
                WatchAction::ExpiredClaim { ticks, amount }
            });
        }
        if matches!(self.phase, Phase::Idle | Phase::Retry) && slot >= self.terms.expiry_slot {
            return Ok(WatchAction::Refund {
                amount: self.terms.max_ticks * self.terms.unit_price,
            });
        }
        Ok(WatchAction::Wait)
    }

    /// Refresh the watch without reserving a collection or issuing a tick.
    /// An unavailable history leaves the outcome unresolved. A mismatched
    /// payer or opening is an error, even if the same pool contains both notes.
    pub fn settlement_status(
        &mut self,
        pool: &ChainShieldedPool,
        slot: u64,
        evidence: Option<PayerEvidence<'_>>,
    ) -> Result<SettlementStatus, String> {
        if let Some(p) = &evidence {
            if p.wallet.owner_root() != self.terms.payer_refund_owner_root
                || p.channel.commitment() != self.leaf
                || pool5_nullifier(
                    &self.terms.channel_key(p.secret),
                    &self.leaf,
                    self.index.into(),
                    &self.scope,
                ) != self.nullifier
            {
                return Err("payer evidence for a different lease".into());
            }
        }
        if self.plan(pool, slot)? != WatchAction::Closed {
            return Ok(SettlementStatus::Unspent);
        }
        let Some(payer) = evidence else {
            return Ok(SettlementStatus::ConsumedUnknown);
        };
        let (ticks, refunded, refund_spent) = match payer.wallet.payword_status(
            pool,
            &self.terms,
            payer.channel,
            self.index.into(),
            payer.secret,
        ) {
            Ok(PayWordStatus::Exhausted) => (self.terms.max_ticks, 0, false),
            Ok(PayWordStatus::Refund {
                ticks,
                output,
                spent,
            }) => (ticks, output.note.amount, spent),
            Ok(PayWordStatus::Open) => return Err("conflicting PayWord consumption".into()),
            Err(_) => return Ok(SettlementStatus::ConsumedUnknown),
        };
        let paid = ticks
            .checked_mul(self.terms.unit_price)
            .ok_or("invalid settled amount")?;
        if ticks > self.terms.max_ticks || paid.checked_add(refunded) != Some(payer.channel.amount)
        {
            return Err("inconsistent lease payout".into());
        }
        Ok(SettlementStatus::Applied {
            ticks,
            paid,
            refunded,
            refund_spent,
        })
    }

    pub(crate) fn verified_ticks(&self) -> u32 {
        self.ticks
    }

    /// Reserve this submission attempt before handing a request to the
    /// authorized settler. Persist the new watch slot first. This is not a
    /// broadcast. Rechecks at later slots may retry the latest claim, with a
    /// new proof if its pinned root aged out. A new observation permits
    /// planning only. Reconcile the original signature and retained risk
    /// before signing a replacement. Only the ledger decides consumption.
    pub fn submit(&mut self, pool: &ChainShieldedPool, slot: u64) -> Result<WatchAction, String> {
        let action = self.plan(pool, slot)?;
        if matches!(
            action,
            WatchAction::Collect { .. }
                | WatchAction::ExpiredClaim { .. }
                | WatchAction::Refund { .. }
        ) {
            self.phase = Phase::Submitted;
        }
        Ok(action)
    }

    /// Delegate observation to a new recipient without handing over a
    /// channel opening or a frame. Keep the returned pin with the controller.
    pub fn seal_for(&self, recipient: &WalletPublicDescriptor) -> Result<(Vec<u8>, Word), String> {
        recipient.verify().map_err(|_| "invalid watch recipient")?;
        let phase = match self.phase {
            Phase::Watching => 0,
            Phase::Idle => 1,
            Phase::Submitted => 2,
            Phase::Retry => 3,
            Phase::Closed => 4,
        };
        let mut body = Zeroizing::new(Vec::new());
        body.extend_from_slice(MAGIC);
        for w in [
            self.scope,
            self.terms.app_tag(),
            self.leaf,
            self.nullifier,
            self.cursor.root,
        ] {
            body.extend_from_slice(&w);
        }
        for n in [self.index, self.ticks, self.cursor.len] {
            body.extend_from_slice(&n.to_le_bytes());
        }
        for n in [self.cursor.slot, self.cursor.spent] {
            body.extend_from_slice(&n.to_le_bytes());
        }
        body.push(phase);
        let wire = seal_note_discovery(&recipient.ek_1024, &recipient.dir_id, &body)
            .and_then(|envelope| envelope.encode())
            .map_err(|_| "watch slot encryption failed")?;
        let pin = sha256(&[MAGIC, &wire]);
        Ok((wire, pin))
    }

    /// The public key alone does not authenticate the writer. Supply an
    /// independently authenticated latest pin, never one from the same relay.
    pub fn resume(
        pool: &ChainShieldedPool,
        slot: u64,
        terms: Pool5PayWordChannelTerms,
        custody: &FaceIdPrfCustody,
        wire: &[u8],
        pin: Word,
    ) -> Result<Self, String> {
        if wire.len() != NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES
            || sha256(&[MAGIC, wire]) != pin
        {
            return Err("watch slot pin mismatch".into());
        }
        let env = NoteDiscoveryEnvelope::decode(wire).map_err(|_| "malformed watch slot")?;
        let data = custody
            .open_note_discovery(&env)
            .map_err(|_| "wrong watch recipient")?;
        if data.len() != 8 + 5 * 32 + 3 * 4 + 2 * 8 + 1 || &data[..8] != MAGIC {
            return Err("invalid watch slot framing".into());
        }
        let mut cur = &data[8..];
        fn read<const N: usize>(cur: &mut &[u8]) -> [u8; N] {
            let (field, rest) = cur.split_at(N);
            *cur = rest;
            field.try_into().unwrap()
        }
        let scope = read(&mut cur);
        if read::<32>(&mut cur) != terms.app_tag() {
            return Err("wrong watch terms".into());
        }
        let leaf = read(&mut cur);
        let nullifier = read(&mut cur);
        let root = read(&mut cur);
        let index = u32::from_le_bytes(read(&mut cur));
        let ticks = u32::from_le_bytes(read(&mut cur));
        let len = u32::from_le_bytes(read(&mut cur));
        let previous = u64::from_le_bytes(read(&mut cur));
        let spent = u64::from_le_bytes(read(&mut cur));
        let phase = match cur[0] {
            0 => Phase::Watching,
            1 if ticks == 0 => Phase::Idle,
            2 => Phase::Submitted,
            3 => Phase::Retry,
            4 => Phase::Closed,
            _ => return Err("invalid watch phase".into()),
        };
        if index >= len
            || u64::from(ticks) > terms.max_ticks
            || !(1..=POOL5_PAYWORD_DEFAULT_MAX_STEPS as u64).contains(&terms.max_ticks)
            || terms.unit_price == 0
            || terms.max_ticks.checked_mul(terms.unit_price).is_none()
        {
            return Err("invalid watch state".into());
        }
        let mut watch = Self {
            scope,
            terms,
            index,
            leaf,
            nullifier,
            ticks,
            cursor: Cursor {
                slot: previous,
                len,
                root,
                spent,
            },
            phase,
        };
        watch.plan(pool, slot)?;
        Ok(watch)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dreggfi_router::DreggFiClientWallet;
    use dreggference_wire::{pool5::POOL5_RECENT_ROOTS_CAP, pool5_payword::ShieldedPayWordPayer};

    const ASSET: Word = [6; 32];
    const SECRET: Word = [7; 32];

    fn lease() -> (
        ChainShieldedPool,
        ShieldedPayWordPayer,
        DrgPool5Note,
        ServiceWatch,
    ) {
        let mut pool = ChainShieldedPool::new(
            ChainDomain::Solana {
                cluster_genesis: [1; 32],
                program_id: [2; 32],
                pool_id: [3; 32],
            },
            POOL5_QUAD_DEPTH,
        )
        .unwrap();
        let scope = pool.pool_scope();
        let payer = ShieldedPayWordPayer::new([4; 32], scope, 5, 2, 500, [9; 32], [8; 32]).unwrap();
        let terms = *payer.terms();
        let note = terms.channel_note(ASSET, 10, &SECRET, [1; 24]);
        pool.deposit_note(note).unwrap();
        let watch = ServiceWatch::new(&pool, scope, terms, &note, 0, &SECRET, 400).unwrap();
        (pool, payer, note, watch)
    }

    #[test]
    fn a_missed_voucher_is_not_an_idle_declaration() {
        let (pool, mut payer, note, mut watch) = lease();
        let terms = *payer.terms();
        assert!(ServiceWatch::new(&pool, [0; 32], terms, &note, 0, &SECRET, 400).is_err());
        assert!(
            ServiceWatch::new(&pool, pool.pool_scope(), terms, &note, 0, &[0; 32], 400).is_err()
        );
        assert_eq!(watch.plan(&pool, 500).unwrap(), WatchAction::Wait);
        watch
            .accept(&payer.issue_tick(4).unwrap().to_wire_bytes())
            .unwrap();
        assert!(watch.confirm_idle().is_err());
        assert_eq!(
            watch.submit(&pool, 500).unwrap(),
            WatchAction::ExpiredClaim {
                ticks: 4,
                amount: 8
            }
        );

        assert_eq!(watch.submit(&pool, 500).unwrap(), WatchAction::Recheck);
        assert_eq!(watch.plan(&pool, 500).unwrap(), WatchAction::Recheck);
        let (_, _, _, mut unused) = lease();
        unused.confirm_idle().unwrap();
        assert_eq!(unused.submit(&pool, 499).unwrap(), WatchAction::Wait);
        assert_eq!(
            unused.submit(&pool, 500).unwrap(),
            WatchAction::Refund { amount: 10 }
        );
        assert_eq!(unused.submit(&pool, 500).unwrap(), WatchAction::Recheck);
        unused
            .accept(&payer.issue_tick(5).unwrap().to_wire_bytes())
            .unwrap();
        assert_eq!(unused.submit(&pool, 500).unwrap(), WatchAction::Recheck);
        assert_eq!(
            unused.submit(&pool, 501).unwrap(),
            WatchAction::ExpiredClaim {
                ticks: 5,
                amount: 10
            }
        );
    }

    #[test]
    fn unrelated_appends_forks_and_uncertain_submissions() {
        let (mut pool, mut payer, _, mut watch) = lease();
        let first = payer.issue_tick(1).unwrap().to_wire_bytes();
        let frame = payer.issue_tick(3).unwrap().to_wire_bytes();
        watch.accept(&frame).unwrap();
        watch.accept(&frame).unwrap();
        assert!(watch.accept(&first).is_err());
        let mut bad = frame;
        bad[107] ^= 1;
        assert!(watch.accept(&bad).is_err());
        let due = WatchAction::Collect {
            ticks: 3,
            amount: 6,
        };
        assert_eq!(
            watch.while_serving(&pool, 449, 50).unwrap(),
            WatchAction::Wait
        );
        assert_eq!(watch.while_serving(&pool, 450, 50).unwrap(), due);
        assert_eq!(watch.submit(&pool, 450).unwrap(), due);
        assert_eq!(watch.submit(&pool, 450).unwrap(), WatchAction::Recheck);
        let initial = pool.clone();
        let append = |pool: &mut ChainShieldedPool, id: u8| {
            pool.deposit_note(DrgPool5Note::standard(ASSET, 1, [id; 32], [id; 24]))
                .unwrap();
        };
        for i in 0..POOL5_RECENT_ROOTS_CAP + 1 {
            append(&mut pool, i as u8);
        }
        assert!(!pool.is_known_root(&initial.current_root()));
        assert_eq!(watch.submit(&pool, 451).unwrap(), due);
        assert!(watch.plan(&pool, 450).is_err());
        assert!(watch.plan(&initial, 452).is_err());
        let mut fork = initial;
        for i in 0..POOL5_RECENT_ROOTS_CAP + 2 {
            append(&mut fork, (i + 1) as u8);
        }
        assert!(watch.plan(&fork, 452).is_err());
        assert_eq!(watch.submit(&pool, 451).unwrap(), WatchAction::Recheck);
    }

    #[test]
    fn encrypted_handoff_never_reopens_consumed_channel() {
        let (mut pool, mut payer, _, mut watch) = lease();
        let terms = *payer.terms();
        let receiver = DreggFiClientWallet::from_webauthn_prf([55; 32], None)
            .unwrap()
            .descriptor();
        let custody = FaceIdPrfCustody::from_prf_secret([55; 32]).unwrap();
        let outsider = FaceIdPrfCustody::from_prf_secret([56; 32]).unwrap();
        let (_, stale_pin) = watch.seal_for(&receiver).unwrap();
        watch
            .accept(&payer.issue_tick(2).unwrap().to_wire_bytes())
            .unwrap();
        assert_eq!(
            watch.submit(&pool, 410).unwrap(),
            WatchAction::Collect {
                ticks: 2,
                amount: 4
            }
        );
        let (wire, pin) = watch.seal_for(&receiver).unwrap();
        assert_eq!(
            wire.len(),
            NoteDiscoveryEnvelope::STANDARD_BUCKET_WIRE_BYTES
        );
        assert!(ServiceWatch::resume(&pool, 410, terms, &outsider, &wire, pin).is_err());
        assert!(ServiceWatch::resume(&pool, 410, terms, &custody, &wire, stale_pin).is_err());
        let mut changed = terms;
        changed.unit_price += 1;
        assert!(ServiceWatch::resume(&pool, 410, changed, &custody, &wire, pin).is_err());
        let mut restored = ServiceWatch::resume(&pool, 410, terms, &custody, &wire, pin).unwrap();
        assert_eq!(restored.plan(&pool, 410).unwrap(), WatchAction::Recheck);

        // Reaching expiry leaves an earned claim alive, with exactly the
        // same uncertainty semantics through another watcher handoff.
        let mut late = ServiceWatch::resume(&pool, 410, terms, &custody, &wire, pin).unwrap();
        assert_eq!(
            late.submit(&pool, 500).unwrap(),
            WatchAction::ExpiredClaim {
                ticks: 2,
                amount: 4
            }
        );
        let (late_wire, late_pin) = late.seal_for(&receiver).unwrap();
        let mut replacement =
            ServiceWatch::resume(&pool, 500, terms, &custody, &late_wire, late_pin).unwrap();
        assert_eq!(
            replacement.submit(&pool, 500).unwrap(),
            WatchAction::Recheck
        );

        // A host-only nullifier observation, deliberately without an output.
        // "Closed" must not be mistaken for proof that the worker was paid.
        let old = pool.clone();
        pool.consume_coreceipt_note(&old.current_root(), watch.nullifier, &ASSET, 0, None)
            .unwrap();
        assert_eq!(pool.current_root(), old.current_root());
        assert_eq!(restored.submit(&pool, 410).unwrap(), WatchAction::Closed);
        assert!(restored.plan(&old, 420).is_err());
        assert_eq!(restored.submit(&pool, 420).unwrap(), WatchAction::Closed);
    }
}
