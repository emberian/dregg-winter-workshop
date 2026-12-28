// SPDX-License-Identifier: AGPL-3.0-or-later
//! Opt-in execution of SpanHistory.Joint.Caller. No registered room or receipt.
//!
//! The caller supplies the independently pinned book, predecessor (including
//! both cursors, the installed policy and schedules) and authenticated archive.
//! Entry 24 checks the child, net writes and preimage. The *host* checks the
//! history against those pins and builds the child from the very same tapes.
//! Neither the digest alone nor an execution obtained outside this producer
//! authenticates the history. Installed Flow authority and any rotation remain external.

use super::{
    Approval, Batch, CustodySpan, FUEL, InboxRecordV3, Keys, Ledger, MAX_BATCHES, MAX_RECORDS, Opening, SemExecution, SemOutcome,
    SemVmProgram, StateAbi, bytes, key, settlement_word,
};
use crate::sem_vm::SemVmStatement;
use crate::solana_squared::{
    batch::{Place, data_root, publish},
    evidence::Exit,
    slot_encrypt::L1WindowEpoch,
    step::{
        CHANGE_FROM, ProvingTape, Root, batch_statement, chain,
        claims::Claim,
        closing::{Shown, closing_book},
        fold::{CLOSING_KEY, Child, FIRST_ROOM, FOLD_KEY, ROOMS},
        on_solana::{self, Entry},
        settle::header_of,
    },
};
use dsig_binfield::BinDigest;
use dsig_field::keccak::keccak_f;
use dsig_solana_wire::{
    bridge_vault::{self as vault, Header, SettleStatementV3, VaultV3},
    keccak::{HostKeccak256, Keccak256Oracle},
    kept::{Kept, joint as host, stage::Plan},
};

const ENTRY: u64 = 24;
type Hash = [u8; 32];

/// Numbers of headers in the first and subsequent epochs (runtime Shares).
#[derive(Clone, Copy)]
pub struct Schedule {
    pub first: u64,
    pub each: u64,
}

impl Schedule {
    fn epoch(self, seq: u64) -> Option<u64> {
        if self.first == 0 || self.each == 0 {
            return None;
        }
        Some(if seq < self.first { 0 } else { 1 + (seq - self.first) / self.each })
    }

    fn start(self, epoch: u64) -> u64 {
        if epoch == 0 { 0 } else { self.first.saturating_add((epoch - 1).saturating_mul(self.each)) }
    }

    // Runtime quorum_seat::{nonce_of, span_slot}. The singleton uses slot
    // zero. Longer spans share the last nonzero slot if numbers are scarce.
    fn approval_nonce(self, first: u64, end: u64) -> Option<u64> {
        let epoch = self.epoch(first)?;
        let start = self.start(epoch);
        let past = self.start(epoch.checked_add(1)?);
        if end <= first || end > past {
            return None;
        }
        let each = CHANGE_FROM.checked_div(past - start)?;
        let level = u64::from((end - first).checked_next_power_of_two()?.ilog2());
        let slot = level.min(each.checked_sub(1)?);
        if level > 0 && slot == 0 {
            return None;
        }
        epoch.checked_mul(dsig_solana_wire::ledger_run::GENERATION)?.checked_add((first - start) * each + slot)
    }
}

/// Pre-rotation installation supplied independently of the proposed opening.
/// A reference must already have been authenticated against its deal.
#[derive(Clone, Copy)]
pub enum Flow {
    Unavailable,
    Coupled(Hash),
    Independent(Hash),
}

#[derive(Clone, Copy)]
pub struct Predecessor<'a> {
    pub vault: Hash,
    pub head: &'a VaultV3,
    pub installed: Opening,
    pub first: u64,
    pub trail: Hash,
    /// Running header deposit link and V3 inbox link at consumed_seq, respectively.
    pub link: Hash,
    pub record_link: Hash,
    pub headers: Schedule,
    pub custody: Schedule,
    pub windows: Option<&'a L1WindowEpoch>,
    pub flow: Flow,
}

/// The archive and the operator's physical batches are distinct inputs.
/// The archive must cover exactly the proposed interval, including empty exits.
pub struct Archived<'a> {
    pub header: &'a Header,
    pub body: &'a [u8],
    /// Assembled::tape, including any recovery blocks appended to far.
    /// Publications with additional off-tape files are unsupported.
    pub tape: &'a ProvingTape,
}

#[derive(Clone, Copy)]
pub struct Request<'a> {
    pub prior: Predecessor<'a>,
    pub pre: &'a Ledger,
    pub archive: &'a [Archived<'a>],
    pub batches: &'a [Batch],
    /// Pending V3 inbox through the predecessor's tip, including the unconsumed suffix.
    pub pending: &'a [InboxRecordV3],
    pub approval: Option<&'a Approval>,
    /// Host opening and public words to compare against the execution.
    pub input: &'a [u8],
    pub public: &'a [u64],
}

struct Checked<'a> {
    opening: host::Opening<'a>,
    context: [u8; host::CONTEXT],
    tape: ProvingTape,
    post: Ledger,
    data: Hash,
    entries: Vec<Entry>,
    section: Vec<u8>,
    records: &'a [InboxRecordV3],
}

struct History {
    tape: ProvingTape,
    post: Ledger,
    trail: Hash,
    link: Hash,
    data: Hash,
}

// Check both every physical run and the final transparent child against
// the same ordered flow and action accounting. Only run-local return and
// remaining fuel come from the execution being checked.
fn expected(tape: &ProvingTape, claims: &[Root], st: &SemVmStatement) -> SemVmStatement {
    batch_statement(
        &tape.inst,
        &tape.pre,
        &tape.post,
        tape.acts,
        &chain(claims),
        [&tape.deposits, &tape.exits],
        [FUEL, st.ret0, st.fuel_out],
    )
}

fn check_step(tape: &ProvingTape, st: &SemVmStatement) -> Result<(), String> {
    let told = tape.told().map_err(|e| format!("joint claims: {e:?}"))?;
    if *st != expected(tape, &told.claims, st) {
        return Err("joint step differs from the archived actions, claims or flows".into());
    }
    Ok(())
}

// Some closing records use only selected fields of a supplied Claim, with
// the rest supplied by the leg proof. Compare the whole claim here. For
// grouped proofs ClosingBook checks the ordered digests against the child.
fn check_shown(mut claims: &[Claim], shown: &[Shown<'_>]) -> Result<(), String> {
    if claims.is_empty() {
        return Err("no joint claims to close".into());
    }
    for item in shown {
        let (width, last) = match *item {
            Shown::Left | Shown::Paired(..) => return Err("joint closing would leave a claim".into()),
            Shown::Bound(c, _) | Shown::Proven(c, _) | Shown::Transmitted(c, _) | Shown::Below(c, _) => (1, Some(c)),
            Shown::Traded(orders, c, _) => {
                let n = orders.proof.statement.outs.first().ok_or("missing order count")?;
                let width = usize::try_from(*n).ok().and_then(|n| n.checked_add(1)).ok_or("joint order overflow")?;
                (width, Some(c))
            }
            Shown::Rights(r) => (r.claims, None),
            Shown::Executed(by) => (by.count(), None),
        };
        let (part, rest) = claims.split_at_checked(width).ok_or("too many joint claims shown")?;
        if part.is_empty() || last.is_some_and(|c| part.last() != Some(c)) {
            return Err("shown claim differs from the ordered physical claims".into());
        }
        claims = rest;
    }
    if !claims.is_empty() {
        return Err("missing joint claim evidence".into());
    }
    Ok(())
}

fn verify_child(tape: &ProvingTape, child: &Child, key: usize, claims: &[Root], statement: SemVmStatement) -> Result<(), String> {
    if child.key != key
        || child.claims != claims
        || child.deposits != tape.deposits
        || child.exits != tape.exits
        || *child.statement() != statement
    {
        return Err("joint child differs from the authenticated tape".into());
    }
    crate::checked::here(|| child.holds())
}

impl<'a> Request<'a> {
    fn interval(&self, opening: &host::Opening<'_>) -> Result<u64, String> {
        let s = opening.statement();
        let p = self.prior;
        let v = p.head;
        let n = self.batches.len();
        if !(1..=MAX_BATCHES).contains(&n) || self.archive.len() != n {
            return Err("incomplete joint archive or invalid batch count".into());
        }
        let end = p.first.checked_add(n as u64).ok_or("joint header overflow")?;
        let cut =
            host::cuts::Cut { position: host::cuts::Position::read(p.vault, v), next: p.first, trail: p.trail, deposit_chain: p.link };
        let next = cut.advance(opening).ok_or("wrong joint starting cut or unchanged root")?;
        if v.frozen
            || next.next != end
            || p.first > p.custody.start(v.batch_seq)
            || (v.batch_seq == 0 && (p.first != 0 || p.trail != [0; 32] || p.link != [0; 32]))
            || (v.consumed_seq == 0 && p.record_link != [0; 32])
            || p.installed.id != super::solana_key(&p.vault)
            || v.state_root != bytes(&self.pre.root())
            || v.consumed_seq != self.pre.inbox
            || s.consumed_to > v.inbox_seq
            || s.next_committee_or_enc_update != [0; 32]
        {
            return Err("joint predecessor mismatch or unsupported rotation".into());
        }
        match (v.seal_window_log2, p.windows) {
            (0, None) => {}
            (1..=vault::MAX_SEAL_WINDOW_LOG2_V3, Some(w)) if w.keys().epoch == v.epoch && w.key_hash() == v.epoch_enc_key_hash => {}
            _ => return Err("wrong predecessor window keys".into()),
        }
        Ok(end)
    }

    // Check each physical batch before joining. The joined tape alone
    // has no evidence of where a logical header ended.
    fn history(&self, end: u64) -> Result<History, String> {
        let p = self.prior;
        let v = p.head;
        let n = self.batches.len();
        let inst = p.installed.instance();
        let epoch = p.headers.epoch(p.first).ok_or("invalid header schedule")?;
        let mut post = self.pre.clone();
        let (mut trail, mut link) = (p.trail, p.link);
        let mut roots = Vec::with_capacity(n);
        let mut joined: Option<ProvingTape> = None;
        for ((batch, row), seq) in self.batches.iter().zip(self.archive).zip(p.first..end) {
            let h = row.header;
            if p.headers.epoch(seq) != Some(epoch)
                || p.custody.epoch(seq) != Some(v.epoch)
                || batch.instance() != &inst
                || batch.pre != post.root()
                || batch.acts == 0
            {
                return Err("wrong archive body, step, epoch or empty batch".into());
            }
            // Runtime appends recovery blocks without introducing pointers.
            // Rebuild the complete tape from the physical batch and accept
            // only these extra blocks. Cover every published byte with ZODA.
            let mut tape = batch.proving_tape();
            let extra = row.tape.far.get(tape.far.len()..).ok_or("short assembled tape")?;
            tape.far.extend_from_slice(extra);
            if &tape != row.tape || row.body != tape.published() {
                return Err("assembled tape differs from the batch or its publication".into());
            }
            let at = Place { instance: p.vault, epoch, seq, tip: h.tip, trail, inbox_chain: link };
            let taken = post.inbox.checked_add(batch.deposits().len() as u64).ok_or("joint inbox overflow")?;
            let exits = batch.exits().iter().map(Exit::of).collect::<Vec<_>>();
            let (zoda, _) = publish(row.body).map_err(|e| format!("joint publication: {e:?}"))?;
            let header = header_of(&at, post.inbox, &post.commitment(), &batch.ledger().commitment(), batch.deposits(), &exits, zoda)
                .map_err(|e| format!("joint header: {e:?}"))?;
            if &header != h {
                return Err("joint header does not cover this batch".into());
            }
            let run = tape.run().map_err(|e| format!("joint step: {e:?}"))?;
            check_step(&tape, &run.statement)?;
            post.replay(row.body).map_err(|e| format!("joint replay: {e:?}"))?;
            if post.inbox != taken || post.commitment() != h.post_state {
                return Err("joint replay differs from the header".into());
            }
            roots.push(data_root(&h.zoda));
            trail = h.leaves(&HostKeccak256);
            link = h.inbox_chain;
            match &mut joined {
                None => joined = Some(tape),
                Some(t) => t.push(tape).map_err(|e| format!("joint tapes: {e:?}"))?,
            }
        }
        let tape = joined.ok_or("empty joint span")?;
        let data = if n == 1 { roots[0] } else { bytes(&chain(&roots.iter().map(key).collect::<Vec<_>>())) };
        Ok(History { tape, post, trail, link, data })
    }

    fn prefix(&self, s: &SettleStatementV3, tape: &ProvingTape, post: &Ledger) -> Result<&'a [InboxRecordV3], String> {
        let p = self.prior;
        let v = p.head;
        // An authenticated queue tip fixes partial consumption too. S uses a
        // zero link for no consumption even when the prior links are nonzero.
        if v.inbox_seq.checked_sub(v.consumed_seq) != Some(self.pending.len() as u64)
            || post.inbox != s.consumed_to
            || bytes(&post.root()) != s.post_root
            || tape.deposits.len() > MAX_RECORDS
            || tape.exits.len() > super::MAX_SPAN_EXITS
        {
            return Err("joint endpoint or queue mismatch".into());
        }
        let mut raw_link = p.record_link;
        for (i, r) in self.pending.iter().enumerate() {
            raw_link = vault::inbox_chain_link_v3(
                &HostKeccak256,
                &raw_link,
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
            if r.seq != v.consumed_seq + i as u64 || raw_link != r.chain {
                return Err("invalid pending record chain".into());
            }
        }
        let records = self.pending.get(..tape.deposits.len()).ok_or("missing joint records")?;
        if raw_link != v.inbox_chain
            || s.consumed_inbox_chain != records.last().map_or([0; 32], |r| r.chain)
            || records.iter().zip(&tape.deposits).any(|(r, d)| r.posted_slot > s.l1_ref_slot || super::span_crossing_of(r) != *d)
        {
            return Err("wrong pending inbox tip or consumption".into());
        }
        Ok(records)
    }

    fn check(&self) -> Result<Checked<'a>, String> {
        if self.batches.iter().any(|batch| !batch.claims().is_empty()) {
            return Err("unclosed joint batch".into());
        }
        self.check_history()
    }

    fn check_history(&self) -> Result<Checked<'a>, String> {
        let opening = host::Opening::read(self.input).ok_or("malformed joint opening")?;
        let s = opening.statement();
        let p = self.prior;
        let v = p.head;
        let end = self.interval(&opening)?;
        let History { tape, post, trail, link, data } = self.history(end)?;
        let records = self.prefix(s, &tape, &post)?;
        let inst = p.installed.instance();
        if let Some(approval) = self.approval {
            if s.proved_committee_root != v.committee_root || approval.members.len() > super::MAX_MEMBERS {
                return Err("joint committee mismatch".into());
            }
            if p.custody.approval_nonce(p.first, end) != Some(approval.nonce) {
                return Err("wrong approval number for the custody interval".into());
            }
            approval.check(&v.committee_root, &settlement_word(s, &data, approval.nonce, &inst))?;
        } else if s.proved_committee_root != [0; 32] {
            return Err("missing joint approval".into());
        }

        let (mode, flow) = match p.flow {
            Flow::Unavailable => (0u64, [0; 32]),
            Flow::Coupled(r) => (1, r),
            Flow::Independent(r) => (2, r),
        };

        let mut words = vec![v.batch_seq, p.first, end, v.consumed_seq];
        for hash in [&p.trail, &trail, &p.link, &link] {
            words.extend(key(hash));
        }
        words.extend(inst);
        words.push(v.epoch);
        words.extend(key(&v.committee_root));
        words.extend(key(&v.epoch_enc_key_hash));
        words.extend([u64::from(v.seal_window_log2), mode]);
        words.extend(key(&flow));
        let context: [u8; host::CONTEXT] =
            words.into_iter().flat_map(u64::to_le_bytes).collect::<Vec<_>>().try_into().map_err(|_| "wrong joint context size")?;
        let entries = post.net_since(self.pre).map_err(|e| format!("joint net: {e:?}"))?;
        let section = on_solana::kept_bytes(&post.beside(), &entries);
        if opening.context() != &context
            || opening.records_digest() != &HostKeccak256.keccak256(&section)
            || self.public != opening.public_words(&HostKeccak256)
        {
            return Err("wrong joint context, records or public words".into());
        }
        Ok(Checked { opening, context, tape, post, data, entries, section, records })
    }
}

fn even_cell(heap: &mut Vec<u64>) -> u64 {
    heap.resize(heap.len().next_multiple_of(4), 0);
    heap.len() as u64 / 2
}

// Region 23 consumes 17 consecutive words per call. The ignored half-cell
// comes only after the last block. The permutation output stride is 11 cells.
fn sponge(heap: &mut Vec<u64>, input: &[u8]) -> Result<(u64, u64, u64), String> {
    let blocks = u32::try_from(input.len() / 136 + 1).map_err(|_| "too many joint sponge blocks")?;
    let p = even_cell(heap);
    let mut padded = input.to_vec();
    padded.resize(blocks as usize * 136, 0);
    padded[input.len()] = 1;
    *padded.last_mut().expect("at least one block") |= 0x80;
    heap.extend(padded.as_chunks::<8>().0.iter().copied().map(u64::from_le_bytes));
    let out = even_cell(heap);
    let mut state = [0u64; 25];
    for i in 0..blocks as usize {
        let at = 2 * p as usize + 17 * i;
        for (lane, word) in state.iter_mut().zip(&heap[at..at + 17]) {
            *lane ^= word;
        }
        keccak_f(&mut state);
        heap.extend_from_slice(&state[..21]);
        heap.push(0);
    }
    Ok((p, out, u64::from(blocks)))
}

// Only word 18 of the old heap changes. All child, key, record, exit and
// approval pointers retain their old absolute cell addresses.
fn extend(heap: &mut Vec<u64>, entries: &[Entry], section: &[u8], post: &Ledger, input: &[u8]) -> Result<(), String> {
    let count = u32::try_from(entries.len()).map_err(|_| "too many joint records")?;
    let ext = even_cell(heap);
    heap[18] = ext;
    heap.extend([0; 8]);
    let (p, out, blocks) = sponge(heap, section)?;
    let (joint, joint_out, _) = sponge(heap, input)?;
    let acc = even_cell(heap);
    heap.extend(post.accounts_root());
    let pairs = even_cell(heap);
    heap.resize(heap.len() + 2 * entries.len(), 0);
    for (i, entry) in entries.iter().enumerate() {
        let old = match &entry.old {
            Some(record) => {
                let old = even_cell(heap);
                heap.extend_from_slice(record.as_flattened());
                old
            }
            None => p + 8 + 12 * i as u64,
        };
        let way = entry.append_way(heap);
        heap[2 * (pairs as usize + i)..][..2].copy_from_slice(&[old, way]);
    }
    heap[2 * ext as usize..][..8].copy_from_slice(&[p, u64::from(count), pairs, out, joint, joint_out, blocks, acc]);
    Ok(())
}

/// The Step statement actually proved and consumed by closing, the closed
/// span, and the result of running the joint caller on that span. The two
/// statements can be compared without executing Step a second time.
pub struct ClaimedRun {
    pub step_key: usize,
    pub step: SemVmStatement,
    pub span: CustodySpan,
    pub exec: SemExecution,
    pub plan: Plan,
}

/// One closing over the next `batches` physical headers in the archive.
/// Supply every claim in order. The two seeds are for Step and ClosingBook.
/// The underlying program proofs (e.g. [`Shown::Transmitted`]) are reused.
#[derive(Clone, Copy)]
pub struct Group<'a> {
    pub batches: usize,
    pub room: &'a str,
    pub shown: &'a [Shown<'a>],
    pub entropy: [Hash; 2],
}

/// Public statements from the actual proofs, before and after discharging
/// the claims of one group. Neither statement alone identifies its headers.
pub struct GroupStatements {
    pub step_key: usize,
    pub step: SemVmStatement,
    pub closed: SemVmStatement,
}

/// The group statements in archive order, the folded span used by entry
/// 24 (also suitable for a separate V3 run), and the checked joint result.
pub struct GroupedRun {
    pub groups: Vec<GroupStatements>,
    pub span: CustodySpan,
    pub exec: SemExecution,
    pub plan: Plan,
}

// Called after check_history authenticated each entire tape, including
// appended recovery blocks. Partition by whole headers, with no gaps,
// overlap or unconsumed suffix. Never accept a second source of tapes.
fn group_tapes(mut rows: &[Archived<'_>], groups: &[Group<'_>]) -> Result<Vec<ProvingTape>, String> {
    if !(2..=rows.len()).contains(&groups.len()) || rows.len() > MAX_BATCHES {
        return Err("invalid joint group count".into());
    }
    let mut tapes = Vec::with_capacity(groups.len());
    for group in groups {
        let (part, rest) = rows.split_at_checked(group.batches).ok_or("joint group exceeds archive")?;
        let (first, more) = part.split_first().ok_or("empty joint group")?;
        let mut tape = first.tape.clone();
        for row in more {
            tape.push(row.tape.clone()).map_err(|e| format!("joint group tapes: {e:?}"))?;
        }
        tapes.push(tape);
        rows = rest;
    }
    if !rows.is_empty() {
        return Err("joint groups leave unused headers".into());
    }
    Ok(tapes)
}

// Both ClosingBook and FoldBook use entry 9 and append the key digest.
// For a fold the expected tape is the entire checked history, independent
// of the partition used to produce its children.
fn verify_discharged(tape: &ProvingTape, child: &Child, key: usize, keys: &Keys) -> Result<(), String> {
    let mut statement = expected(tape, &[], child.statement());
    statement.entry_region = 9;
    statement.args.extend(keys.digest());
    verify_child(tape, child, key, &[], statement)
}

/// Private candidate program loaded by digest. There is no default program
/// lookup and no route from this object to a registered prover.
pub struct JointBook {
    program: SemVmProgram,
}

impl JointBook {
    pub fn load(encoded: &[u8], expected: &BinDigest) -> Result<Self, String> {
        let program = SemVmProgram::from_lean_state_book_bytes(encoded).map_err(|e| format!("joint book: {e:?}"))?;
        if program.book_digest() != expected
            || program.state_abi() != Some(StateAbi { nargs: 4, nouts: 24 })
            || program.regions().get(ENTRY as usize).is_none_or(|r| r.name != "ssq_span_joint")
        {
            return Err("wrong joint book digest, ABI or entry".into());
        }
        Ok(Self { program })
    }

    /// Check and join the physical batches into one direct, claimless step
    /// child in the selected existing room. The caller still has to authorize
    /// settlement (including force timing) and retain the authenticated cut.
    pub fn run(
        &self,
        keys: &Keys,
        request: &Request<'_>,
        table: Kept,
        room: &str,
        entropy: Hash,
    ) -> Result<(SemExecution, Plan), String> {
        let (c, arena) = self.prepare(keys, request, room, entropy)?;
        self.finish(c, table, arena)
    }

    /// Prove the checked physical tapes as one step child and close every
    /// claim, in order. The two seeds are for the step and closing proofs.
    /// Return the very span whose arena entry 24 checked, for a separate V3
    /// run. The caller still supplies the authenticated history and cut and
    /// must authorize settlement as for [`Self::run`].
    pub fn run_claimed(
        &self,
        keys: &Keys,
        request: &Request<'_>,
        table: Kept,
        room: &str,
        shown: &[Shown<'_>],
        entropy: [Hash; 2],
    ) -> Result<ClaimedRun, String> {
        let c = request.check_history()?;
        let tape = &c.tape;
        check_shown(&tape.claims, shown)?;
        let key = FIRST_ROOM + ROOMS.iter().position(|r| *r == room).ok_or("unknown joint step room")?;
        let told = tape.told().map_err(|e| format!("joint claims: {e:?}"))?;
        let batch = tape.prove_child(room, entropy[0]).map_err(|e| format!("joint child: {e:?}"))?;
        verify_child(tape, &batch, key, &told.claims, expected(tape, &told.claims, batch.statement()))?;

        let closed = closing_book()
            .prove_child(&tape.inst, keys, &batch, shown, entropy[1])
            .map_err(|e| format!("joint closing: {e:?}"))?;
        let step_key = batch.key;
        let step = batch.proof.statement;
        drop(batch.proof.proof);
        let mut statement = expected(tape, &[], closed.statement());
        statement.entry_region = 9; // ClosingBook, as in fold::Child::read
        statement.args.extend(keys.digest());
        verify_child(tape, &closed, CLOSING_KEY, &[], statement)?;

        let (span, arena) = self.span(keys, request, &c, closed)?;
        let (exec, plan) = self.finish(c, table, arena)?;
        Ok(ClaimedRun { step_key, step, span, exec, plan })
    }

    /// Close two or more consecutive groups separately, then fold them
    /// once for both the candidate and the caller's V3 span. A closed
    /// child's zero residual does not say *which* claims it discharged.
    /// Build each closing here from its checked Step child and evidence.
    /// The same external history and authorization requirements as
    /// [`Self::run_claimed`] apply.
    pub fn run_grouped(
        &self,
        keys: &Keys,
        request: &Request<'_>,
        table: Kept,
        groups: &[Group<'_>],
        fold_tag: u8,
    ) -> Result<GroupedRun, String> {
        let c = request.check_history()?;
        let tapes = group_tapes(request.archive, groups)?;
        // Check even the last group's claim order and transmitted calls
        // before spending a proof on the first. ClosingBook also verifies
        // the calls together with their Step proof in the existing room.
        for (group, tape) in groups.iter().zip(&tapes) {
            check_shown(&tape.claims, group.shown)?;
            for item in group.shown {
                if let Shown::Transmitted(claim, call) = item {
                    call.check_node(&tape.inst, claim)?;
                }
            }
        }

        let mut children = Vec::with_capacity(groups.len());
        let mut statements = Vec::with_capacity(groups.len());
        for (group, tape) in groups.iter().zip(tapes) {
            let step_key = FIRST_ROOM + ROOMS.iter().position(|r| *r == group.room).ok_or("unknown joint step room")?;
            let told = tape.told().map_err(|e| format!("joint claims: {e:?}"))?;
            let batch = tape.prove_child(group.room, group.entropy[0]).map_err(|e| format!("joint group step: {e:?}"))?;
            verify_child(&tape, &batch, step_key, &told.claims, expected(&tape, &told.claims, batch.statement()))?;
            let closed = closing_book()
                .prove_child(&tape.inst, keys, &batch, group.shown, group.entropy[1])
                .map_err(|e| format!("joint group closing: {e:?}"))?;
            verify_discharged(&tape, &closed, CLOSING_KEY, keys)?;
            statements.push(GroupStatements { step_key, step: batch.proof.statement, closed: closed.statement().clone() });
            children.push(closed);
        }
        let folded = super::fold_children(&c.tape.inst, keys, children, fold_tag).map_err(|e| format!("joint fold: {e:?}"))?;
        verify_discharged(&c.tape, &folded, FOLD_KEY, keys)?;
        let (span, arena) = self.span(keys, request, &c, folded)?;
        let (exec, plan) = self.finish(c, table, arena)?;
        Ok(GroupedRun { groups: statements, span, exec, plan })
    }

    fn finish(&self, c: Checked<'_>, table: Kept, arena: Vec<u64>) -> Result<(SemExecution, Plan), String> {
        let exec = self.execute(&c.opening, arena)?;
        let st = &exec.statement;
        let public = [&st.args[..], &st.pre_root, &st.settled_root, &st.outs].concat();
        let plan = c
            .opening
            .plan_records(&HostKeccak256, &public, &c.context, table, c.section)
            .ok_or("joint records do not open the two roots")?;
        Ok((exec, plan))
    }

    fn prepare<'a>(&self, keys: &Keys, request: &Request<'a>, room: &str, entropy: Hash) -> Result<(Checked<'a>, Vec<u64>), String> {
        let c = request.check()?;
        let child = c.tape.prove_child(room, entropy).map_err(|e| format!("joint child: {e:?}"))?;
        check_step(&c.tape, child.statement())?;
        let (_, arena) = self.span(keys, request, &c, child)?;
        Ok((c, arena))
    }

    fn span(&self, keys: &Keys, request: &Request<'_>, c: &Checked<'_>, child: Child) -> Result<(CustodySpan, Vec<u64>), String> {
        let s = c.opening.statement();
        let p = request.prior;
        let mut span = CustodySpan::new(child, p.vault, p.installed, request.pre, c.records.to_vec(), p.record_link, s.l1_ref_slot)?;
        if let Some(a) = request.approval {
            span = span.approved(s.next_committee_or_enc_update, c.data, a.clone())?;
        }
        if &span.statement() != s {
            return Err("joint child does not settle this V3 statement".into());
        }
        let mut arena = span.arena(keys).map_err(|e| format!("joint child arena: {e:?}"))?;
        extend(&mut arena, &c.entries, &c.section, &c.post, request.input)?;
        Ok((span, arena))
    }

    fn execute(&self, opening: &host::Opening<'_>, arena: Vec<u64>) -> Result<SemExecution, String> {
        let s = opening.statement();
        let exec = self
            .program
            .execute_with_args(ENTRY, 0, 0, &key(&s.instance_id), FUEL, key(&s.pre_root), arena)
            .map_err(|e| format!("joint execution: {e:?}"))?;
        let st = &exec.statement;
        if st.outcome != SemOutcome::Ok {
            return Err(format!("joint entry refused: {:?}", st.outcome));
        }
        if !opening.matches_run(&HostKeccak256, &st.args, &st.pre_root, &st.settled_root, &st.outs) {
            return Err("joint run differs from the host statement".into());
        }
        Ok(exec)
    }
}

#[cfg(test)]
#[path = "custody_span_joint_tests.rs"]
mod tests;
