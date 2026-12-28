// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shadow computation for SpanHistory.Joint.preimage. Never signs, changes the
//! vault or accepts a proof. Callers must independently authenticate the prior
//! cut, policy, installed step, records and V3 settlement. An endpoint match
//! alone cannot authenticate an intermediate payment.

use super::{Settlement, span_data};
use crate::book::{Assembled, flows_of};
use crate::l1::clean;
use crate::terms::Shares;
use dsig_solana_wire::{
    bridge_vault::{Header, VaultV3},
    keccak::{HostKeccak256, Keccak256Oracle},
    ledger_run::bytes,
};
use panzk_zkvm::solana_squared::{
    batch::{Place, data_root, publish},
    step::{Ledger, Root, on_solana, settle::header_of},
};

type Hash = [u8; 32];

/// The next absolute header and both chains at that point. The header
/// deposit link is distinct from V3's raw inbox record chain.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Cut {
    pub next: u64,
    pub trail: Hash,
    pub link: Hash,
}

/// The installed predecessor's policy. A forced-window key does not
/// supply a Flow reference, nor does a successor in the statement.
#[derive(Clone, Copy, Debug)]
pub enum Flow {
    Unavailable,
    Coupled(Hash),
    Independent(Hash),
}

/// Schedules can differ, e.g. one producer epoch across two vault epochs.
#[derive(Clone, Copy, Debug)]
pub struct Context {
    pub vault: Hash,
    pub step: Root,
    pub headers: Shares,
    pub custody: Shares,
    pub flow: Flow,
}

pub struct History {
    context: Context,
    first: Cut,
    end: Cut,
    pre: Hash,
    consumed: u64,
    initial: Ledger,
    ledger: Ledger,
    roots: Vec<Hash>,
    exits: Vec<clean::ExitLeaf>,
}

impl History {
    pub fn begin(context: Context, first: Cut, ledger: &Ledger) -> Self {
        Self {
            context, first, end: first, pre: bytes(&ledger.root()), consumed: ledger.inbox,
            initial: ledger.clone(), ledger: ledger.clone(), roots: Vec::new(), exits: Vec::new(),
        }
    }

    /// Feed a locally assembled batch after the normal execution checks.
    /// Replay is an additional consistency check, not a proof verifier.
    pub fn push(&mut self, batch: &Assembled) -> Result<(), String> {
        if batch.batch.instance() != &self.context.step || batch.inbox != self.ledger.inbox {
            return Err("wrong step instance or starting inbox".into());
        }
        self.append(&batch.header, &batch.data)
    }

    /// Replay an isolated Step batch whose claims will be checked by the
    /// closing prover. No production admission path accepts this fixture.
    #[cfg(test)]
    pub(crate) fn push_step(
        &mut self, h: &Header, batch: &panzk_zkvm::solana_squared::step::Batch,
    ) -> Result<(), String> {
        if batch.instance() != &self.context.step || h.post_state != batch.ledger().commitment() {
            return Err("wrong step instance or post-state".into());
        }
        self.append(h, &batch.published())
    }

    fn append(&mut self, h: &Header, data: &[u8]) -> Result<(), String> {
        let c = self.context;
        let at = self.end;
        let next = at.next.checked_add(1).ok_or("logical sequence overflow")?;
        if h.instance != c.vault || h.seq != at.next || h.trail != at.trail
            || h.epoch != c.headers.epoch_of(at.next) || h.epoch != c.headers.epoch_of(self.first.next)
            || c.custody.epoch_of(at.next) != c.custody.epoch_of(self.first.next)
            || h.prev_state != self.ledger.commitment()
        {
            return Err("discontinuous settlement history".into());
        }
        if !data.len().is_multiple_of(8) {
            return Err("partial word in batch publication".into());
        }
        let (deposits, exits) = flows_of(data).ok_or("invalid published crossings")?;
        let taken = self.ledger.inbox.checked_add(deposits.len() as u64).ok_or("inbox overflow")?;
        if taken != h.inbox || publish(data).map_err(|e| format!("publication: {e:?}"))?.0 != h.zoda {
            return Err("header does not cover this publication".into());
        }
        // Replay can partially mutate its receiver on an error. Advance
        // neither the ledger nor either chain until every check succeeds.
        let mut after = self.ledger.clone();
        after.replay(data).map_err(|e| format!("history replay: {e:?}"))?;
        let place = Place {
            instance: c.vault, epoch: h.epoch, seq: at.next, inbox_chain: at.link,
            tip: h.tip, trail: at.trail,
        };
        let expected = header_of(&place, self.ledger.inbox, &self.ledger.commitment(),
            &after.commitment(), &deposits, &exits, h.zoda).map_err(|e| format!("history header: {e:?}"))?;
        if expected != *h || after.inbox != taken {
            return Err("header differs from replay".into());
        }
        self.exits.extend(clean::leaves(&exits)?);
        self.roots.push(data_root(&h.zoda));
        self.ledger = after;
        self.end = Cut { next, trail: h.leaves(&HostKeccak256), link: h.inbox_chain };
        Ok(())
    }

    /// The exact header, final records and flags derived from the replay.
    pub fn record_bytes(&self) -> Result<Vec<u8>, String> {
        let entries = self.ledger.net_since(&self.initial).map_err(|e| format!("span records: {e:?}"))?;
        Ok(on_solana::kept_bytes(&self.ledger.beside(), &entries))
    }

    /// Compare the reconstructed range to a separately checked approval
    /// and pre-rotation vault. Derive the records field from the starting
    /// ledger and verified replay, including the final four header blocks.
    pub fn finish(&self, prior: &VaultV3, settlement: &Settlement) -> Result<Opening, String> {
        self.opening(prior, settlement, HostKeccak256.keccak256(&self.record_bytes()?))
    }

    // The fixed layout vectors deliberately supply a known 32-byte suffix.
    fn opening(&self, prior: &VaultV3, settlement: &Settlement, kept: Hash) -> Result<Opening, String> {
        let c = self.context;
        let s = &settlement.statement;
        let first = self.first;
        let end = self.end;
        let raw = prior.batch_seq;
        if prior.frozen || raw == u64::MAX || raw > first.next
            || first.next > c.custody.start(raw) || (raw == 0 && first != Cut::default())
            || prior.epoch != c.custody.epoch_of(first.next) || prior.seal_window_log2 > 8
            || prior.state_root != self.pre || prior.consumed_seq != self.consumed
        {
            return Err("inconsistent predecessor".into());
        }
        let (mode, flow) = match c.flow {
            Flow::Unavailable => (0u64, [0; 32]),
            Flow::Coupled(r) if r != [0; 32] && prior.seal_window_log2 != 0
                && prior.epoch_enc_key_hash != [0; 32] => (1, r),
            Flow::Independent(r) if r != [0; 32] => (2, r),
            _ => return Err("invalid installed Flow reference".into()),
        };
        let data = match self.roots.as_slice() {
            [] => return Err("empty settlement history".into()),
            [one] => *one,
            many => span_data(many),
        };
        let total = self.exits.iter().filter(|e| e.mint == [0; 32])
            .try_fold(0u64, |sum, e| sum.checked_add(e.amount)).ok_or("exit total overflow")?;
        // The V3 record chain and the header deposit link have different
        // encodings. A partial V3 prefix still needs its own record check.
        if s.consumed_to == prior.consumed_seq {
            if s.consumed_inbox_chain != [0; 32] { return Err("unexpected inbox link".into()); }
        } else if s.consumed_to == prior.inbox_seq && s.consumed_inbox_chain != prior.inbox_chain {
            return Err("wrong V3 inbox tip".into());
        }
        if s.l1_ref_slot < prior.last_l1_ref_slot
            || (s.proved_committee_root != [0; 32] && s.proved_committee_root != prior.committee_root)
            || s.instance_id != c.vault || s.pre_root != self.pre || s.post_root != bytes(&self.ledger.root())
            || s.consumed_to != self.ledger.inbox || s.consumed_to > prior.inbox_seq
            || s.exits_count as usize != self.exits.len() || s.exits_sol_total != total
            || s.exits_merkle_root != clean::root(&c.vault, &self.exits)? || settlement.data != data
        {
            return Err("settlement differs from history".into());
        }

        // Same 76 little-endian words as the Lean preimage. Keep S verbatim.
        let mut input = [0u8; 608];
        input[..8].copy_from_slice(b"SSQJNT01");
        input[8..264].copy_from_slice(&s.to_bytes());
        input[264..272].copy_from_slice(&raw.to_le_bytes());
        input[272..280].copy_from_slice(&first.next.to_le_bytes());
        input[280..288].copy_from_slice(&end.next.to_le_bytes());
        input[288..296].copy_from_slice(&prior.consumed_seq.to_le_bytes());
        input[296..328].copy_from_slice(&first.trail);
        input[328..360].copy_from_slice(&end.trail);
        input[360..392].copy_from_slice(&first.link);
        input[392..424].copy_from_slice(&end.link);
        input[424..456].copy_from_slice(&bytes(&c.step));
        input[456..464].copy_from_slice(&prior.epoch.to_le_bytes());
        input[464..496].copy_from_slice(&prior.committee_root);
        input[496..528].copy_from_slice(&prior.epoch_enc_key_hash);
        input[528..536].copy_from_slice(&u64::from(prior.seal_window_log2).to_le_bytes());
        input[536..544].copy_from_slice(&mode.to_le_bytes());
        input[544..576].copy_from_slice(&flow);
        input[576..].copy_from_slice(&kept);
        Ok(Opening { input, end })
    }
}

/// A candidate opening for differential checks. This creates no authority.
pub struct Opening {
    input: [u8; 608],
    end: Cut,
}

impl Opening {
    /// All 76 little-endian words of the proposed joint opening, including the records digest.
    pub fn input(&self) -> &[u8; 608] { &self.input }
    pub fn end(&self) -> Cut { self.end }
    /// Compare an independently supplied opening and expected commitment to
    /// the locally reconstructed canonical encoding, including its length.
    pub fn matches(&self, claimed: &[u8], expected: Hash) -> bool {
        claimed == self.input.as_slice() && expected == self.digest()
    }
    pub fn digest(&self) -> Hash { HostKeccak256.keccak256(&self.input) }
}

#[cfg(test)]
mod tests;
