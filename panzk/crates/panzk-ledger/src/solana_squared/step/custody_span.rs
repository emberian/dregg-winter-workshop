// SPDX-License-Identifier: AGPL-3.0-or-later
//! Multi-batch folded or closed custody span settled by a single `LastProof`
//! (Lean `PanZk.Zkvm.SolanaSquaredBook.SettleV3Span*`).
//!
//! `CustodySpanBook` (`custodySpanBook fixed`, 19 regions) verifies **one** transparent child
//! proof (`FoldBook`, `ClosingBook`, or a step-room batch) under the pinned key-registry digest
//! `fixed` (`Keys::digest`), enforces zero remaining claims (`claims == ∅`), walks the combined
//! `InboxRecordV3` prefix (treating native `kind == 1` records as forced calls with a refund scan
//! over the exit tape, while minted records always stay bridged token deposits) and Keccak-256
//! `ExitV3` Merkle tree against the child's deposit and exit digests, verifies committee `Approval`
//! (or force-window `com == 0 → rot == 0 ∧ nrec < 2^32 ∧ acts == nrec + calls`), and outputs the
//! exact 32-word `SettleStatementV3` consumed by `SolanaLift.Vault.Clean`.
//!
//! The driver bounds each fold to 64 input children. The receipt binds the combined
//! transition and has no batch-count field. A bounced forced call cannot close until a
//! closing lane discharges `Claim::Stuck`, so vaults keep native `kind == 1` enqueues closed by
//! default.

use std::path::Path;

use dsig_solana_wire::bridge_vault::{self as vault, ExitV3, InboxRecordV3, SettleStatementV3};
use dsig_solana_wire::claim_run::dg;
use dsig_solana_wire::keccak::HostKeccak256;
use dsig_solana_wire::ledger_run as wire;

use super::custody::{Approval, crossing_of, leaf_of, opening};
use super::super::account;
use super::super::approval::settlement_word;
use super::super::fold::{self, Child, Keys, ORDERS_KEY, RIGHTS_KEY, fold_book};
use super::super::last_wire::{LastOpening, LastWireProof};
use super::*;
use crate::sem_vm::TableOpening;
use crate::solana_squared::solana_key;

#[path = "custody_span_joint.rs"]
pub mod joint;

/// Emitted book file in `artifacts/sem_vm/` (`scripts/emit-all panzk/solana-squared-custody-span`).
pub const SPAN_BOOK: &str = "solana_squared_custody_span.semstate";

/// Entry region of `custodySpanBook` (`rSpanSettle = 9`, after `TransparentMachine.machineBook`'s `0..8`).
pub const ENTRY: u64 = 9;

/// Maximum inputs to one balanced fold (six levels).
pub const MAX_BATCHES: usize = 64;

/// Maximum number of combined inbox records covered by [`custody_span_room`] (`ssq_span_record` activations).
pub const MAX_RECORDS: usize = 256;

/// These bounds come from the region counts, even where the vault accepts more.
pub const MAX_SPAN_EXITS: usize = 256;
pub const MAX_MEMBERS: usize = 8;

/// Opening used both for the recorded shape and for live proofs under wired-19.plan.
pub const SPAN_OPENING: LastOpening =
    LastOpening::paths(TableOpening { log_inv_rate: 4, final_vars: 7, grinding: 24, first_fold: 6, fold: 6 });

fn key(b: &[u8; 32]) -> Root {
    dg(b)
}

fn bytes(x: &Root) -> [u8; 32] {
    wire::bytes(x)
}

/// How a record of the vault's queue enters the ledger (Lean `spanCrossing`): a native record of the kind of a forced message is
/// that call, bound to its payload and to who has the lamports back. A mint takes precedence over the record's kind.
pub fn span_crossing_of(record: &InboxRecordV3) -> Crossing {
    if record.mint == [0; 32] && record.kind == vault::INBOX_KIND_FORCED_PUBLIC_TX {
        Crossing {
            to: dg(&record.l2_recipient),
            n: record.amount,
            kind: wire::CALL,
            data: wire::carried(&dg(&record.refund_to), &dg(&record.payload_hash)),
        }
    } else {
        crossing_of(record)
    }
}

fn append_record(a: &mut Vec<u64>, r: &InboxRecordV3) {
    a.extend([r.seq, r.posted_slot]);
    a.extend(key(&r.mint));
    a.extend([r.amount, InboxRecordV3::kind_and_decimals_u64(r.kind, r.decimals)]);
    a.extend(key(&r.refund_to));
    a.extend(key(&r.l2_recipient));
    a.extend(key(&r.payload_hash));
}

fn append_exit(a: &mut Vec<u64>, x: &Crossing) {
    a.extend(x.to);
    a.extend(x.data);
    a.extend([x.n, x.kind]);
}

/// The fixed tile room of `custodySpanBook` (19 regions: `0..8` `TransparentMachine`, `9..18` span entry & helpers).
///
/// Regions `0..8` match `fold::root_room()` so any single `"small"`, `"open"`, `"fold"`, or `"closing"` child fits.
/// Regions `10..18` hold the registry chain (up to eight keys plus its terminal), up to `256` combined inbox records, `256` combined exits
/// (`512` pruned Merkle tree internal nodes and `512` leaves), an 8-member / 6-signer committee quorum, and `256`
/// refund-scan steps for native `kind == 1` forced calls.
pub fn custody_span_room() -> SemTileCounts {
    let root = fold::root_room();
    let mut activations = root.activations[..9].to_vec();
    activations.extend([
        1,   // 9: ssq_span_settle (entry)
        9,   // 10: ssq_fold_chain (six span/leg keys, up to two execution keys, terminal)
        MAX_RECORDS, // 11: ssq_span_record
        MAX_SPAN_EXITS, // 12: ssq_span_out
        512, // 13: ssq_span_node (pruned 2048-leaf Keccak-256 tree for <= 256 exits)
        512, // 14: ssq_span_leaf
        MAX_MEMBERS, // 15: ssq_span_member (up to 8 committee members)
        128, // 16: ssq_span_climb (up to 8 signers * 11 lanes/signer = 88)
        256, // 17: ssq_span_sig (up to 8 signers * 32 bytes = 256)
        256, // 18: ssq_span_returned (refund scan over exit tape for native kind=1 calls)
    ]);
    SemTileCounts {
        activations,
        arena_words: 2 << 20,
        hash_ops: 8_192,
    }
}

/// The emitted custody span book (`custodySpanBook fixed`) loaded for a pinned [`Keys`] registry.
pub struct CustodySpanBook {
    program: SemVmProgram,
    fixed: Root,
}

impl CustodySpanBook {
    /// Load the book and remember the expected registry. Entry 9 compares the
    /// key chain with the actual digest compiled into the book on every run.
    ///
    /// Proofs borrow their program for `'static`, so the loaded program is kept until process exit
    /// (matching [`fold::FoldBook::read_root`]).
    pub fn read(sem_vm: &Path, keys: &Keys) -> Result<&'static Self, String> {
        let path = sem_vm.join(SPAN_BOOK);
        let bytes = std::fs::read(&path)
            .map_err(|e| format!("{}: {e} (scripts/emit-all panzk/solana-squared-custody-span)", path.display()))?;
        let program = SemVmProgram::from_lean_state_book_bytes(&bytes).map_err(|e| format!("{e:?}"))?;
        if program.state_abi() != Some(StateAbi { nargs: 4, nouts: 20 }) {
            return Err(format!("{}: not a custody span book (expected StateAbi 4/20)", path.display()));
        }
        Ok(Box::leak(Box::new(CustodySpanBook { program, fixed: keys.digest() })))
    }

    pub fn program(&self) -> &SemVmProgram {
        &self.program
    }

    /// Execute `span` on `custodySpanBook`, checking that the run succeeds and its 32 public words
    /// match [`CustodySpan::statement`] identically.
    pub fn run(&self, keys: &Keys, span: &CustodySpan) -> Result<SemExecution, StepError> {
        if keys.digest() != self.fixed {
            return Err(StepError::Shape("custody span keys do not match pinned book registry"));
        }
        let s = span.statement();
        let arena = span.arena(keys)?;
        self.run_input(&s, arena)
    }

    /// Execute an arbitrary pre-built arena against the expected [`SettleStatementV3`].
    pub fn run_input(&self, statement: &SettleStatementV3, arena: Vec<u64>) -> Result<SemExecution, StepError> {
        let exec = self.program.execute_with_args(
            ENTRY,
            0,
            0,
            &key(&statement.instance_id),
            FUEL,
            key(&statement.pre_root),
            arena,
        )?;
        let st = &exec.statement;
        if st.outcome != SemOutcome::Ok {
            return Err(StepError::Refused);
        }
        let words = statement.to_words();
        if st.args[..] != words[..4]
            || st.pre_root[..] != words[4..8]
            || st.settled_root[..] != words[8..12]
            || st.outs[..] != words[12..]
        {
            return Err(StepError::Shape("a custody span run that does not say the vault's statement"));
        }
        Ok(exec)
    }

    /// Prove `span` on the last-proof wire in [`custody_span_room`] under `opening`.
    pub fn prove_last_wire(
        &'static self,
        keys: &Keys,
        span: &CustodySpan,
        opening: LastOpening,
        room: &SemTileCounts,
        entropy: [u8; 32],
    ) -> Result<LastWireProof, StepError> {
        LastWireProof::of(&self.program, self.run(keys, span)?, opening, room, entropy)
            .map_err(StepError::from)
    }

    /// Shape files (`header.txt`, `cursors.txt`, `calls.txt`, `shape.txt`, `runs.txt`) that
    /// `ssq-lastproof-emit <dir> custody-span` reads to emit `last_proof_span.rows`.
    ///
    /// Uses a 1-batch sample span padded to the full 19-region [`custody_span_room`] (`0..8` child
    /// verifier, `9` entry, `10` keys chain, `11` inbox record, `12..14` exit + Keccak-256 tree,
    /// `15..17` committee approval, `18` `ssq_span_returned` refund scan).
    pub fn shape_files(&'static self, keys: &Keys, last_opening: LastOpening) -> Result<Vec<(&'static str, String)>, StepError> {
        let bad = |_| StepError::Shape("custody span sample");
        let vault = [0x5a; 32];
        let names = opening(&vault, [2; 50]);
        let one = super::super::keys::Keys::new([14; 32]);
        let acct = [404, 4, 4, 4];
        let out_to = [909, 9, 9, 9];
        let pre_ledger = Ledger::genesis(vec![(acct, account(&one.vk(), &ZERO))], &[])?;
        let refund_to = [0xb0; 32];
        let l2_recipient = bytes(&acct);
        let chain = vault::inbox_chain_link_v3(
            &HostKeccak256,
            &[0; 32],
            0,
            10,
            &[0; 32],
            1_000_000,
            &refund_to,
            &l2_recipient,
            0,
            0,
            &[0; 32],
        );
        let rec = InboxRecordV3 {
            seq: 0,
            posted_slot: 10,
            mint: [0; 32],
            amount: 1_000_000,
            refund_to,
            l2_recipient,
            kind: 0,
            decimals: 0,
            payload_hash: [0; 32],
            chain,
        };
        let mut b = Batch::new(names.instance(), &pre_ledger);
        b.deposit_back(acct, rec.amount, key(&rec.refund_to))?;
        let (salt, pays, fee) = ([70, 0, 0, 0], 300, 5);
        let exits = vec![Crossing::value(out_to, pays)];
        let tx = tx_of(&salt, &exits, [acct].into_iter());
        let moves = Moves::lamports(-((pays + fee) as i64));
        let sig = one
            .sign(0, &b.leg_digest(&tx, &acct, &[1, 0, 0, 0], &moves).ok_or(StepError::Shape("leg digest"))?)
            .ok_or(StepError::Shape("sign"))?;
        let legs = vec![StepLeg { key: acct, commitment: [1, 0, 0, 0], moves, auth: Auth::Signed(sig) }];
        b.transaction(&Transaction { salt, legs, exits, fee, ..Transaction::default() })?;
        let (child, _) = b.prove_child("small", [1; 32])?;
        let span = CustodySpan::new(child, vault, names, &pre_ledger, vec![rec], [0; 32], 50).map_err(bad)?;
        let member = super::super::keys::Keys::sizing();
        let (rotation, data, nonce) = ([7; 32], [8; 32], 0);
        let m = span.signs(rotation, &data, nonce);
        let sig_m = member.sign_change(nonce, &m).ok_or(StepError::Shape("committee sig"))?;
        let approved = span
            .approved(rotation, data, Approval { threshold: 1, members: vec![(member.vk(), Some(sig_m))], nonce })
            .map_err(bad)?;
        let proof = self.prove_last_wire(keys, &approved, last_opening, &custody_span_room(), [0; 32])?;
        Ok(proof.files()?)
    }
}

/// Fold `1..=64` consecutive transparent [`Child`] proofs into one root [`Child`] via a balanced
/// binary tree of [`fold_book`] proofs.
///
/// A single child is returned directly (zero extra fold steps). For `B` children (`2 <= B <= 64`),
/// performs `B - 1` binary folds at tree depth `ceil(log2(B)) <= 6`.
pub fn fold_children(inst: &Root, keys: &Keys, mut children: Vec<Child>, entropy_tag: u8) -> Result<Child, StepError> {
    if children.is_empty() || children.len() > MAX_BATCHES {
        return Err(StepError::Shape("custody span requires 1..=64 batches"));
    }
    let book = fold_book();
    let mut round = 0u8;
    while children.len() > 1 {
        let mut next = Vec::with_capacity(children.len().div_ceil(2));
        let mut iter = children.into_iter();
        let mut pair_idx = 0u8;
        while let Some(left) = iter.next() {
            if let Some(right) = iter.next() {
                let mut seed = [entropy_tag; 32];
                seed[0] = round;
                seed[1] = pair_idx;
                let merged = book.prove_child(inst, keys, &[&left, &right], seed)?;
                next.push(merged);
                pair_idx = pair_idx.wrapping_add(1);
            } else {
                next.push(left);
            }
        }
        children = next;
        round = round.wrapping_add(1);
    }
    Ok(children.pop().expect("nonempty"))
}

/// A 1..=64 batch span (proved as a claimless `Child` of `step_book`, `fold_book`, or `closing_book`)
/// together with the vault's combined inbox records, reference slot, and optional committee approval.
#[derive(Clone)]
pub struct CustodySpan {
    child: Child,
    vault: [u8; 32],
    names: Opening,
    pre_roots: [Root; 3],
    pre_header: [u64; 5],
    records: Vec<InboxRecordV3>,
    /// The inbox's chain before the first record of this span.
    prev: [u8; 32],
    l1_ref_slot: u64,
    rotation: [u8; 32],
    approval: Option<(Approval, [u8; 32])>,
}

impl CustodySpan {
    /// Construct a custody span from a claimless [`Child`] proof, the vault key and [`Opening`],
    /// the ledger state before the first batch of the span (`pre_ledger`, opened by `openM` for `i0`),
    /// the combined inbox records consumed across the span, the inbox chain before the first record,
    /// and the chosen L1 reference slot.
    pub fn new(
        child: Child,
        vault: [u8; 32],
        names: Opening,
        pre_ledger: &Ledger,
        records: Vec<InboxRecordV3>,
        prev: [u8; 32],
        l1_ref_slot: u64,
    ) -> Result<Self, String> {
        if child.statement().pre_root != pre_ledger.root() {
            return Err("child pre_root does not match pre_ledger".into());
        }
        let roots = [pre_ledger.acc.root(), pre_ledger.done.root(), pre_ledger.registry.root()];
        let header = [pre_ledger.vault, pre_ledger.fees, pre_ledger.inbox, pre_ledger.slot, pre_ledger.bond_pool];
        Self::opened(child, vault, names, roots, header, records, prev, l1_ref_slot)
    }

    /// [`Self::new`] for whoever has the opening of the state before the span and not the ledger: the roots of its accounts, of what
    /// is done and of its registry, and its vault, fees, inbox, slot and bond pool. [`CustodySpanBook::run`] compares them with the child's first root,
    /// and nothing before it does: run the span before anybody signs it.
    #[allow(clippy::too_many_arguments)]
    pub fn opened(
        child: Child,
        vault: [u8; 32],
        names: Opening,
        pre_roots: [Root; 3],
        pre_header: [u64; 5],
        records: Vec<InboxRecordV3>,
        prev: [u8; 32],
        l1_ref_slot: u64,
    ) -> Result<Self, String> {
        let inbox = pre_header[2];
        if !child.claims.is_empty() || child.statement().outs.get(1..5) != Some(ZERO.as_slice()) {
            return Err("a custody span child must leave zero claims (discharge them via ClosingBook first)".into());
        }
        if matches!(child.key, ORDERS_KEY | RIGHTS_KEY) || child.key >= super::super::sbpf_closing::FIRST {
            return Err("a leg proof cannot settle a custody span".into());
        }
        if names.id != solana_key(&vault) {
            return Err("the vault opening id does not match the vault key".into());
        }
        let st = child.statement();
        if st.args.len() < 4 || st.args[..4] != names.instance() {
            return Err("child instance does not match vault opening".into());
        }
        if records.len() > MAX_RECORDS {
            return Err(format!("span has {} records, exceeding MAX_RECORDS ({MAX_RECORDS})", records.len()));
        }
        if records.len() != child.deposits.len() {
            return Err(format!(
                "record count ({}) does not match child deposit count ({})",
                records.len(),
                child.deposits.len()
            ));
        }
        inbox.checked_add(records.len() as u64).ok_or("full inbox")?;
        let mut chain = prev;
        for (i, (r, d)) in records.iter().zip(&child.deposits).enumerate() {
            let want_seq = inbox + i as u64;
            if r.seq != want_seq {
                return Err(format!("record {i} has seq {}, expected {want_seq}", r.seq));
            }
            if r.posted_slot > l1_ref_slot {
                return Err(format!("record {i} posted at slot {} after l1_ref_slot {l1_ref_slot}", r.posted_slot));
            }
            if span_crossing_of(r) != *d {
                return Err(format!("record {i} does not match child deposit crossing"));
            }
            chain = vault::inbox_chain_link_v3(
                &HostKeccak256,
                &chain,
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
            if r.chain != chain {
                return Err(format!("record {i} inbox chain does not match prev chain link"));
            }
        }
        if child.exits.len() > MAX_SPAN_EXITS {
            return Err(format!("span has {} exits, exceeding the room bound {MAX_SPAN_EXITS}", child.exits.len()));
        }
        child.exits.iter().try_fold(0u64, |sum, x| sum.checked_add(x.lamports())).ok_or("span SOL exit total overflow")?;
        Ok(CustodySpan {
            child,
            vault,
            names,
            pre_roots,
            pre_header,
            records,
            prev,
            l1_ref_slot,
            rotation: [0; 32],
            approval: None,
        })
    }

    /// Attach committee approval over this span's statement, successor commitment `rotation`, and `data` root.
    pub fn approved(mut self, rotation: [u8; 32], data: [u8; 32], approval: Approval) -> Result<Self, String> {
        if approval.members.len() > MAX_MEMBERS {
            return Err("a custody span fits at most eight committee members".into());
        }
        if approval.root().is_none() {
            return Err("invalid committee approval (threshold or empty members)".into());
        }
        self.rotation = rotation;
        self.approval = Some((approval, data));
        Ok(self)
    }

    /// The same span over another child, compared with nothing: what the book itself makes of a child that [`Self::new`] refuses.
    #[cfg(any(test, feature = "deterministic-testing"))]
    pub fn over_unchecked(mut self, child: Child) -> Self {
        self.child = child;
        self
    }

    pub fn child(&self) -> &Child {
        &self.child
    }

    pub fn records(&self) -> &[InboxRecordV3] {
        &self.records
    }

    fn statement_for(&self, committee: [u8; 32]) -> SettleStatementV3 {
        let h = &HostKeccak256;
        let leaves: Vec<ExitV3> = self.child.exits.iter().map(leaf_of).collect();
        SettleStatementV3 {
            instance_id: self.vault,
            pre_root: bytes(&self.child.statement().pre_root),
            post_root: bytes(&self.child.statement().settled_root),
            next_committee_or_enc_update: self.rotation,
            exits_merkle_root: vault::exit_v3_root(h, &self.vault, &leaves),
            exits_count: leaves.len() as u32,
            exits_sol_total: leaves.iter().filter(|x| x.mint == [0; 32]).map(|x| x.amount).sum(),
            proved_committee_root: committee,
            consumed_inbox_chain: self.records.last().map_or([0; 32], |r| r.chain),
            consumed_to: self.pre_header[2] + self.records.len() as u64,
            l1_ref_slot: self.l1_ref_slot,
        }
    }

    /// The exact 32-word `SettleStatementV3` consumed by `SolanaLift.Vault.Clean`.
    pub fn statement(&self) -> SettleStatementV3 {
        self.statement_for(self.approval.as_ref().and_then(|(a, _)| a.root()).unwrap_or([0; 32]))
    }

    /// What committee members sign for this span settlement ([`settlement_word`]).
    pub fn signs(&self, rotation: [u8; 32], data: &[u8; 32], nonce: u64) -> Root {
        let mut statement = self.statement_for([0; 32]);
        statement.next_committee_or_enc_update = rotation;
        settlement_word(&statement, data, nonce, &self.names.instance())
    }

    /// Build the exact heap arena expected by `SettleV3SpanProgram.spanSettleProg`.
    pub fn arena(&self, keys: &Keys) -> Result<Vec<u64>, SemVmError> {
        let mut a = Vec::new();
        // Cells 0..8 (words 0..18): pre-root ledger header for `openM`.
        a.extend_from_slice(self.pre_roots.as_flattened());
        a.extend_from_slice(&self.pre_header);
        a.push(0);
        // Cell 9 (words 18..20): (0, names_cell = 10).
        const NAMES_CELL: u64 = 10;
        a.extend([0, NAMES_CELL]);
        debug_assert_eq!(a.len(), 20);
        // `names + 0..9` (words 20..40): 10-cell vault opening (`instM`).
        let names_words = self.names.words();
        debug_assert_eq!(names_words.len(), 20);
        a.extend_from_slice(&names_words);
        // `names + 10..20` (words 40..62): 11 metadata cells (22 words).
        const META_WORDS: usize = 22;
        let meta_at = a.len();
        a.resize(meta_at + META_WORDS, 0);
        // Child descriptor main block (even-cell aligned).
        a.resize(a.len().next_multiple_of(4), 0);
        let desc = keys
            .get(self.child.key)
            .ok_or_else(|| SemVmError::Execution("a custody span child of no key".into()))?;
        let kid_base = desc.append_main_block(&mut a, &self.child.proof.streams()?)?;
        // Registered key-list digests (`keysFirst` must be an even cell for `Fold.chainProg`).
        a.resize(a.len().next_multiple_of(4), 0);
        let keys_first = a.len() as u64 / 2;
        let key_names = keys.names();
        let keys_count = key_names.len() as u64;
        for d in key_names {
            a.extend(d);
        }
        let cell = |a: &Vec<u64>| a.len() as u64 / 2;
        // `rtape`: 10 cells (20 words) per inbox record.
        let rtape = cell(&a);
        for r in &self.records {
            append_record(&mut a, r);
        }
        // Five cells per exit.
        let xtape = cell(&a);
        for x in &self.child.exits {
            append_exit(&mut a, x);
        }
        // `ctape`: even-cell aligned for `spanMembersM` (`readD`) and `spanMemberProg`.
        a.resize(a.len().next_multiple_of(4), 0);
        let ctape = cell(&a);
        if let Some((p, data)) = &self.approval {
            a.extend([p.nonce, 0, p.threshold, p.members.len() as u64]);
            a.extend(key(data));
            let mut lanes = Lanes::default();
            lanes.members(p.threshold, &p.members);
            let at = a.len();
            a.extend(&lanes.tape);
            let far = cell(&a);
            lanes.refs.iter().for_each(|i| a[at + i] = far + 2 * a[at + i]);
            a.extend(lanes.far.as_flattened());
        }
        let s = self.statement();
        let meta = [
            vec![
                self.records.len() as u64,
                self.child.exits.len() as u64,
                self.l1_ref_slot,
                rtape,
                xtape,
                ctape,
            ],
            key(&self.prev).to_vec(),
            key(&s.proved_committee_root).to_vec(),
            key(&self.rotation).to_vec(),
            vec![kid_base, self.child.key as u64, keys_first, keys_count],
        ]
        .concat();
        debug_assert_eq!(meta.len(), META_WORDS);
        a[meta_at..meta_at + META_WORDS].copy_from_slice(&meta);
        Ok(a)
    }
}

#[cfg(test)]
#[path = "custody_span_tests.rs"]
mod tests;
