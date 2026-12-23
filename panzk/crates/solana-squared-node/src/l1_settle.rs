// SPDX-License-Identifier: AGPL-3.0-or-later
//! Settling a batch, which may stop anywhere and be begun again.
//!
//! What follows what is decided by [`program`], which is made from `activities/Settlement.lean`; that file has what holds of it however
//! often it is interrupted. Here is what each operation asks of L1 or does there. An operation answers yes or no only when L1 did: a
//! transaction or a read without an answer ends the attempt ([`Unlanded::Unanswered`]) and leaves the account of the work as it is, for the next one.
//!
//! The work of a batch, the check of its proof or the run of its items, is in one account at an address that the payer and the vault
//! determine. Whoever restarts with the payer's key finds it there without having kept anything.

use dsig_solana_wire::bridge_vault::members_root;
use dsig_solana_wire::samasika::slot_at;
use dsig_solana_wire::ledger_run::{Counters, RUN_LEN, Run};

use super::*;

#[rustfmt::skip]
#[path = "l1_settlement.rs"]
mod program;
use program::{SettlementOp, vouched, worked};

/// Deposits or exits told in one `CHECK_FLOWS`.
const FLOWS: usize = 20;
/// Calls a check may take after its proof is written. The largest rooms take some fifty.
const MAX_CRANKS: usize = 512;
/// Records of deposits closed by one transaction.
const CLOSED_AT_ONCE: usize = 16;
/// The number of the run that settles a batch, among those of its payer ([`VaultClient::run_address`]).
const SETTLEMENT_RUN: u64 = u64::MAX;

/// What L1 does before the vault settles.
pub(super) enum Work<'a> {
    /// The vault takes its committee's word.
    Vouched,
    Check(Check<'a>),
    Run(Steps<'a>),
    #[cfg(feature = "last-proof")]
    Last(LastCheck<'a>),
}

/// A last proof, and what its batch took in and paid.
#[cfg(feature = "last-proof")]
#[derive(Clone, Copy)]
pub(super) struct LastCheck<'a> {
    pub proof: &'a LastProof,
    pub flows: [&'a [Crossing]; 2],
}

/// The check of a proof.
pub(super) struct Check<'a> {
    pub vk_words: &'a [u64],
    /// The rows of the circuits the key runs over.
    pub book_words: &'a [u64],
    pub proof_words: &'a [u64],
    /// The deposits the batch took in, and the exits it paid.
    pub flows: [&'a [Crossing]; 2],
}

/// The run of a batch's items.
pub(super) struct Steps<'a> {
    pub opening: &'a [u8],
    /// The items, by transaction.
    pub packed: Vec<Vec<u8>>,
}

impl Check<'_> {
    /// Bytes of its account.
    fn space(&self) -> Result<usize, String> {
        Ok(8 * (machine::state_words(self.vk_words).ok_or("the words are not a proof's key")? + self.proof_words.len()))
    }

    /// What is to be written of the proof, by offset. The words before are the key's, and the check takes them from it.
    fn chunks(&self) -> Result<impl Iterator<Item = (usize, &[u8])>, String> {
        let from = 8 * machine::written_from(self.vk_words);
        let bytes = machine::bytes(self.proof_words).get(from..).ok_or("a proof shorter than its header")?;
        Ok(bytes.chunks(CHUNK).enumerate().map(move |(i, c)| (from + i * CHUNK, c)))
    }

    /// Whether the check in `held` is of this proof for batch `h`, as far as it went: every word it has read is the proof's.
    fn fits(&self, held: &[u8], h: &Header) -> Result<bool, String> {
        if held.len() != self.space()? {
            return Ok(false);
        }
        let mut w = words(held);
        if w[machine::c::MAGIC] != machine::CHECK_MAGIC || machine::bytes(&w[machine::c::KEY..machine::c::PHASE]) != sealed_key_digest(self.vk_words) {
            return Ok(false);
        }
        let from = machine::written_from(self.vk_words);
        let there = &w[w.len() - self.proof_words.len()..];
        let differs = (from..there.len()).find(|&i| there[i] != self.proof_words[i]);
        // One that is read stays as it is, and those before it too.
        if differs.is_some_and(|i| !machine::writable(&w, i as u64)) {
            return Ok(false);
        }
        if w[machine::c::PHASE] < machine::DONE {
            return Ok(true);
        }
        let b = settle::batch(&mut w).ok_or("a check shorter than its layout")?;
        Ok(b.told().is_none() || (settle::digest(&b.vault), b.seq) == (h.instance, h.seq))
    }
}

impl Steps<'_> {
    /// How many of its transactions' items the run in `held` has taken; `None` when it is not this one.
    fn taken(&self, held: &[u8], payer: Address, h: &Header, v: &[u8]) -> Result<Option<usize>, String> {
        let Some(held) = <&[u8; RUN_LEN]>::try_from(held).ok().and_then(Run::read) else { return Ok(None) };
        // As `RUN_OPEN` begins it.
        let o = self.opening;
        if o.len() != 3 * 32 + 4 * 8 {
            return Err("not the opening of a ledger".into());
        }
        let root = |at: usize| words(&o[at..at + 32]).try_into().expect("4 words");
        let mut c = Counters::default();
        (c.acc, c.done, c.reg) = (root(0), root(32), root(64));
        (c.vault, c.fees, c.slot, c.bond) = (u64_at(o, 96)?, u64_at(o, 104)?, u64_at(o, 112)?, u64_at(o, 120)?);
        c.inst = words(&v[vault::V_EXECUTION..vault::V_WINDOW]).try_into().expect("4 words");
        (c.inbox, c.seq) = (u64_at(v, vault::V_INBOX)?, h.seq);
        let mut run = Run::new(payer, h.instance, bytes_at(v, vault::V_INBOX_CHAIN)?, c);
        for (n, items) in self.packed.iter().enumerate() {
            if run == held {
                return Ok(Some(n));
            }
            if run.items(&HostKeccak256, items).is_err() {
                return Ok(None);
            }
        }
        Ok((run == held).then_some(self.packed.len()))
    }
}

pub(super) fn words(b: &[u8]) -> Vec<u64> {
    b.chunks_exact(8).map(|w| u64::from_le_bytes(w.try_into().expect("8 bytes"))).collect()
}

/// One attempt.
pub(super) struct Settling<'a, R> {
    pub(super) l1: &'a VaultClient<R>,
    pub(super) h: &'a Header,
    cert: &'a Certificate,
    /// Signs the settlement.
    by: &'a Keypair,
    work: Work<'a>,
    units: u64,
    /// Why the answers that were no were.
    refused: Vec<String>,
}

impl<R: L1Rpc> VaultClient<R> {
    /// Settle batch `h`, going on from wherever an earlier attempt with this payer stopped: the compute units it took. An error is
    /// L1's reasons not to have it, or that L1 did not answer, and then it is to be tried again.
    pub(super) fn settle(&self, h: &Header, cert: &Certificate, work: Work<'_>) -> Result<u64, String> {
        let by = self.payer()?;
        let mut s = Settling { l1: self, h, cert, by, work, units: 0, refused: vec![] };
        let by_word = matches!(s.work, Work::Vouched);
        let ask = |op: SettlementOp| s.ask(op).map_err(|e| format!("the settlement of batch {} stopped at {:?}: {e}", h.seq, op.name()));
        let settled = if by_word { vouched(ask) } else { worked(ask) }?;
        if settled { Ok(s.units) } else { Err(s.refused.join("; ")) }
    }

    /// The payer's account for checks of this vault's proofs, and the seed it has under the payer's key.
    pub(super) fn check_address(&self) -> Result<(Pubkey, String), String> {
        let seed = hex::encode(&self.vault_address[..16]);
        let at = Pubkey::create_with_seed(&self.payer()?.pubkey(), &seed, &self.program()).map_err(|e| format!("the address of a check: {e:?}"))?;
        Ok((at, seed))
    }

    /// Close the accounts of a settlement's work that this payer has, and the records of the deposits that were taken in ([`L1Action::Tidy`]).
    pub(super) fn tidy(&self) -> Result<u64, String> {
        let (payer, mut units) = (self.payer()?, 0);
        for (at, op) in [(self.check_address()?.0, vault::CHECK_CLOSE), (self.run_address(SETTLEMENT_RUN)?, vault::RUN_CLOSE)] {
            if self.account(&at)?.is_some_and(|a| a.owner == self.program_id) {
                units += self.send(&[self.ix(vec![signer(payer), rw(at)], vec![op])], &[payer], CALL_UNITS)?;
            }
        }
        Ok(units + self.close_deposits(u64_at(&self.vault_data()?, vault::V_INBOX)?)?)
    }

    /// Close the records of deposits before `inbox`, which batches took in: their rent goes back to who paid it. Those that an earlier
    /// attempt left are next to the last. They go from the first on, so what an interruption leaves is still next to the last.
    fn close_deposits(&self, inbox: u64) -> Result<u64, String> {
        let (mut closing, mut end, mut units) = (Vec::new(), inbox, 0);
        while end > 0 {
            let some = end.saturating_sub(MOST_ACCOUNTS as u64)..end;
            let records: Vec<Pubkey> = some.clone().map(|i| self.record(vault::DEPOSIT_SEED, i)).collect();
            let mut found = Vec::new();
            for (record, held) in records.iter().zip(self.rpc.accounts(&records)?) {
                let Some(held) = held.filter(|r| r.owner == self.program_id && r.data.len() >= vault::DEPOSIT_LEN) else { continue };
                let payer = Pubkey::new_from_array(bytes_at(&held.data, vault::D_PAYER)?);
                found.push(self.ix(vec![ro(self.vault()), rw(*record), rw(payer)], vec![vault::DEPOSIT_CLOSE]));
            }
            if found.is_empty() {
                break;
            }
            closing.splice(..0, found);
            end = some.start;
        }
        for some in closing.chunks(CLOSED_AT_ONCE) {
            units += self.send(some, &[self.payer()?], HEAVY_UNITS)?;
        }
        Ok(units)
    }
}

impl<R: L1Rpc> Settling<'_, R> {
    fn no(&mut self, why: impl Into<String>) -> Result<bool, String> {
        self.refused.push(why.into());
        Ok(false)
    }

    /// Send a transaction: whether L1 took it.
    pub(super) fn sent(&mut self, instructions: &[Instruction], by: &[&Keypair], units: u32) -> Result<bool, String> {
        match self.l1.try_send(instructions, by, units) {
            Ok(n) => {
                self.units += n;
                Ok(true)
            }
            Err(Unlanded::Refused(why)) => self.no(why),
            Err(Unlanded::Unanswered(why)) => Err(why),
        }
    }

    /// Where the work's account is.
    fn address(&self) -> Result<Pubkey, String> {
        match self.work {
            Work::Vouched => Err("a vault that takes its committee's word has no work done".into()),
            Work::Check(_) => Ok(self.l1.check_address()?.0),
            #[cfg(feature = "last-proof")]
            Work::Last(_) => Ok(self.l1.check_address()?.0),
            Work::Run(_) => self.l1.run_address(SETTLEMENT_RUN),
        }
    }

    /// The work's account. Lamports that somebody sent to an address nobody has made an account at are none.
    fn account(&self) -> Result<Option<Vec<u8>>, String> {
        Ok(self.l1.account(&self.address()?)?.filter(|a| a.owner == self.l1.program_id).map(|a| a.data))
    }

    fn ask(&mut self, op: SettlementOp) -> Result<bool, String> {
        let (l1, h) = (self.l1, self.h);
        #[cfg(feature = "last-proof")]
        if let Work::Last(LastCheck { proof, flows }) = self.work {
            match op {
                SettlementOp::Held => return Ok(self.last_held(proof)?.any()),
                SettlementOp::Fits => return self.last_fits(proof),
                SettlementOp::Clear => return self.last_clear(proof),
                SettlementOp::Make => return self.last_make(proof),
                SettlementOp::Work => return self.last(proof, flows),
                _ => {}
            }
        }
        match op {
            SettlementOp::Next => {
                let v = l1.vault_data()?;
                let seq = u64_at(&v, vault::V_SEQ)?;
                if v[vault::V_FROZEN] == 1 {
                    return self.no("the vault is frozen");
                }
                let epoch = self.committee(&v)?.epoch;
                if (h.instance, h.epoch, h.seq) != (l1.vault_address, epoch, seq) || h.prev_state[..] != v[vault::V_STATE..vault::V_LAST_BATCH] {
                    return self.no(format!("batch {} of epoch {} does not follow the vault, which is at batch {seq} of epoch {epoch}", h.seq, h.epoch));
                }
                Ok(true)
            }
            SettlementOp::Certified => {
                let c = self.committee(&l1.vault_data()?)?;
                if members_root(&HostKeccak256, self.cert.members.as_flattened()) != c.members_root {
                    return self.no("a certificate of another committee");
                }
                match self.signatures(&c) {
                    Ok(_) => Ok(true),
                    Err(why) => self.no(why),
                }
            }
            SettlementOp::Due => {
                let mut read = l1.rpc.accounts(&[l1.vault(), SYSVAR_CLOCK])?.into_iter();
                let (v, clock) = (l1.of_vault(read.next().flatten())?, read.next().flatten().ok_or("no clock on this L1")?);
                let now = slot_at(u64_at(&v, vault::V_GENESIS)?, u64_at(&v, vault::V_SLOT_LEN)?, u64_at(&clock.data, 0)?);
                if now.is_some_and(|n| h.tip.slot <= n) {
                    return Ok(true);
                }
                self.no(format!("batch {} is of slot {}, which has not begun: L1 is in {now:?}", h.seq, h.tip.slot))
            }
            SettlementOp::Held => Ok(self.account()?.is_some()),
            SettlementOp::Fits => {
                let Some(held) = self.account()? else { return Ok(false) };
                match &self.work {
                    Work::Check(c) => c.fits(&held, h),
                    Work::Run(r) => Ok(r.taken(&held, l1.payer()?.pubkey().to_bytes(), h, &l1.vault_data()?)?.is_some()),
                    _ => Ok(false),
                }
            }
            SettlementOp::Clear => {
                let op = if matches!(self.work, Work::Run(_)) { vault::RUN_CLOSE } else { vault::CHECK_CLOSE };
                let payer = l1.payer()?;
                self.sent(&[l1.ix(vec![signer(payer), rw(self.address()?)], vec![op])], &[payer], CALL_UNITS)
            }
            SettlementOp::Make => self.make(),
            SettlementOp::Work => match &self.work {
                Work::Check(_) => self.check(),
                Work::Run(_) => self.run(),
                _ => Ok(false),
            },
            SettlementOp::Settle => {
                let c = self.committee(&l1.vault_data()?)?;
                let data = [&[vault::SETTLE][..], &h.to_bytes(), &[0], self.cert.members.as_flattened()].concat();
                let last = if h.inbox == 0 { SYSTEM } else { l1.record(vault::DEPOSIT_SEED, h.inbox - 1) };
                let (batch, next) = (l1.record(vault::BATCH_SEED, h.seq), l1.record(vault::DEPOSIT_SEED, h.inbox));
                let mut accounts = vec![signer(self.by), rw(l1.vault()), rw(batch), ro(last), ro(next), ro(SYSVAR_INSTRUCTIONS), ro(SYSTEM)];
                if !matches!(self.work, Work::Vouched) {
                    accounts.push(ro(self.address()?));
                }
                self.sent(&[self.signatures(&c)?, l1.ix(accounts, data)], &[self.by], CALL_UNITS)
            }
            SettlementOp::Ours => {
                let v = l1.vault_data()?;
                let after = h.seq.checked_add(1) == Some(u64_at(&v, vault::V_SEQ)?);
                Ok(h.instance == l1.vault_address && after && v[vault::V_LAST_BATCH..vault::V_SEQ] == h.digest(&HostKeccak256))
            }
            // Nothing depends on the answer, and what is left the next batch's settlement finds.
            SettlementOp::Tidy => {
                let closed = l1.close_deposits(h.inbox);
                self.units += closed.as_ref().unwrap_or(&0);
                Ok(closed.is_ok())
            }
        }
    }

    fn committee(&self, v: &[u8]) -> Result<Handoff, String> {
        Ok(Handoff::from_body(self.l1.vault_address, &bytes_at(v, vault::V_COMMITTEE)?))
    }

    fn signatures(&self, c: &Handoff) -> Result<Instruction, String> {
        signatures_of(self.cert, &cert_message(&self.h.digest(&HostKeccak256)), c.quorum as usize)
    }

    /// Make the work's account and begin it, in one transaction.
    fn make(&mut self) -> Result<bool, String> {
        let (l1, payer) = (self.l1, self.l1.payer()?);
        let all = match &self.work {
            Work::Run(r) => {
                let data = [&[vault::RUN_OPEN][..], &SETTLEMENT_RUN.to_le_bytes(), r.opening].concat();
                vec![l1.ix(vec![signer(payer), ro(l1.vault()), rw(self.address()?), ro(SYSTEM)], data)]
            }
            Work::Check(c) => {
                use solana_system_interface::instruction::{allocate_with_seed, assign_with_seed, transfer};
                let (vk, _) = (l1.seal_key(c.vk_words)?, l1.seal_key(c.book_words)?);
                let ((at, seed), space, me, program) = (l1.check_address()?, c.space()?, payer.pubkey(), l1.program());
                // Not `create_account_with_seed`, which refuses an address that somebody has sent a lamport.
                let missing = l1.rpc.rent_exempt_minimum(space)?.saturating_sub(l1.balance(&at.to_bytes())?);
                vec![
                    transfer(&me, &at, missing),
                    allocate_with_seed(&at, &me, &seed, space as u64, &program),
                    assign_with_seed(&at, &me, &seed, &program),
                    l1.ix(vec![signer(payer), ro(vk), rw(at)], vec![vault::CHECK_OPEN]),
                ]
            }
            _ => return Ok(false),
        };
        self.sent(&all, &[payer], CALL_UNITS)
    }

    /// Send a call of the work. A refusal counts only if the account is as it was before: otherwise a transaction of an earlier attempt landed after all,
    /// this one was made for what was there before it, and the next attempt goes on from what is.
    pub(super) fn step(&mut self, account: Pubkey, seen: &[u8], instructions: &[Instruction], units: u32) -> Result<bool, String> {
        let took = self.sent(instructions, &[self.l1.payer()?], units)?;
        if !took && self.l1.rpc.data_prefix(&account, seen.len())?.as_deref() != Some(seen) {
            return Err(format!("the work of batch {} moved on under this attempt: {}", self.h.seq, self.refused.join("; ")));
        }
        Ok(took)
    }

    /// Add the items that the run does not have.
    fn run(&mut self) -> Result<bool, String> {
        let (l1, payer, run) = (self.l1, self.l1.payer()?, self.address()?);
        let mut held = self.account()?.ok_or("the run's account is gone")?;
        let Work::Run(r) = &self.work else { return Ok(false) };
        let taken = r.taken(&held, payer.pubkey().to_bytes(), self.h, &l1.vault_data()?)?;
        let Some(taken) = taken else { return self.no("the run is not this batch's") };
        for items in r.packed[taken..].to_vec() {
            let data = [&[vault::RUN_ITEMS][..], &items].concat();
            if !self.step(run, &held, &[l1.ix(vec![signer(payer), rw(run)], data)], HEAVY_UNITS)? {
                return Ok(false);
            }
            held = self.account()?.ok_or("the run's account is gone")?;
        }
        Ok(true)
    }

    /// Write what the check does not have of the proof and check it, call by call, then tell what the batch took in and paid.
    fn check(&mut self) -> Result<bool, String> {
        let Work::Check(Check { vk_words, book_words, proof_words, flows }) = self.work else { return Ok(false) };
        let c = Check { vk_words, book_words, proof_words, flows };
        let (l1, payer, check) = (self.l1, self.l1.payer()?, self.address()?);
        let (vk, book) = (l1.seal_key(vk_words)?, l1.seal_key(book_words)?);
        let held = self.account()?.ok_or("the check's account is gone")?;
        let proof = held.len().checked_sub(8 * proof_words.len()).ok_or("the check's account is too small")?;
        // An account is zero where nothing is written.
        let mut rest = c.chunks()?.filter(|(at, c)| held[proof + at..][..c.len()] != **c);
        let mut cranks = 0;
        let head = loop {
            let head = l1.rpc.data_prefix(&check, 8 * machine::c::LEN)?.ok_or("the check's account is gone")?;
            if u64_at(&head, 8 * machine::c::PHASE)? >= machine::DONE {
                break l1.rpc.data_prefix(&check, 8 * (machine::c::LEN + size_of::<settle::Batch>() / 8))?.ok_or("the check's account is gone")?;
            }
            let more = rest.next();
            if more.is_none() {
                cranks += 1;
                if cranks > MAX_CRANKS {
                    return self.no(format!("the check of the proof is not done after {MAX_CRANKS} calls"));
                }
            }
            let there = more.map_or(proof_words.len(), |(at, c)| (at + c.len()) / 8);
            let write = more.map(|(at, c)| {
                let data = [&[vault::CHECK_WRITE][..], &(at as u32).to_le_bytes(), c].concat();
                l1.ix(vec![signer(payer), rw(check)], data)
            });
            let data = [&[vault::CHECK_CRANK][..], &CRANK_UNITS.to_le_bytes(), &(there as u32).to_le_bytes()].concat();
            let crank = l1.ix(vec![signer(payer), ro(vk), ro(book), rw(check)], data);
            if !self.step(check, &head, &write.into_iter().chain([crank]).collect::<Vec<_>>(), CRANK_UNITS)? {
                return Ok(false);
            }
        };
        if u64_at(&head, 8 * machine::c::PHASE)? == machine::SETTLED {
            return Ok(true);
        }
        self.tell(check, head, flows, &sealed_key_digest(vk_words))
    }

    /// Tell the finished check, whose account begins with `head`, what the batch took in and paid and that the vault settles by its key `key`.
    pub(super) fn tell(&mut self, check: Pubkey, mut head: Vec<u8>, flows: [&[Crossing]; 2], key: &[u8; 32]) -> Result<bool, String> {
        let (l1, payer) = (self.l1, self.l1.payer()?);
        let told = settle::batch(&mut words(&head)).ok_or("a check shorter than its layout")?.told();
        let first = u64_at(&l1.vault_data()?, vault::V_INBOX)?;
        let (deposits, exits) = told.map_or((0, 0), |(inbox, exits)| (inbox.saturating_sub(first) as usize, exits as usize));
        let left = [(settle::DEPOSIT, flows[0], deposits), (settle::EXIT, flows[1], exits)];
        let mut parts: Vec<(u8, &[Crossing])> =
            left.iter().flat_map(|(kind, list, told)| list.get(*told..).unwrap_or_default().chunks(FLOWS).map(|part| (*kind, part))).collect();
        // The first call names the vault's batch, so one of no flows has one too.
        if told.is_none() && parts.is_empty() {
            parts.push((settle::DEPOSIT, &[]));
        }
        let accounts = vec![signer(payer), ro(l1.vault()), rw(check)];
        for (kind, part) in parts {
            let data = [vault::CHECK_FLOWS, kind].into_iter().chain(part.iter().flat_map(Crossing::to_bytes)).collect();
            if !self.step(check, &head, &[l1.ix(accounts.clone(), data)], HEAVY_UNITS)? {
                return Ok(false);
            }
            head = l1.rpc.data_prefix(&check, head.len())?.ok_or("the check's account is gone")?;
        }
        let data = [&[vault::CHECK_SETTLE][..], key].concat();
        self.step(check, &head, &[l1.ix(accounts, data)], CALL_UNITS)
    }
}
