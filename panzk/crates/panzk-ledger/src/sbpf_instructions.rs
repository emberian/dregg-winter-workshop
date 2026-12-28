// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent composition of sparse sBPF proofs for one legacy message.
//! The ledger walk charges once, supplies the instruction's exact account indices
//! and privileges, and carries the raw intermediate images until finalization.
//! Each invocation starts with INSTRUCTION_UNITS, as in SolanaProof::run.
//!
//! [SignedMessage] authenticates a direct Ed25519 signature. [posted] checks a
//! V3 queue link and the ledger's credit. Only the invocation logic is shared.

pub mod posted;

use crate::solana_squared::{
    evidence::{self, Aside, Chain, INSTRUCTION_UNITS, Walked},
    operator::signed_by,
    step::{
        Root, Transaction,
        claims::{Claim, EvItem, message_salt},
        sbpf_evidence_book::{legacy_stack_len, opening},
    },
};
use crate::{
    bushel_host::digest50,
    gigacircuit_ram::SparseBoundarySlot,
    sbpf_zk_exec::{self as sbpf, SbpfShardInput, SbpfVersion, SparseProgramImage, SparsePublicIo, SparseRunProof, cpi},
    solana_slot::{
        account_proof::AccountInfoSnapshot as Image,
        partial_zk::{COMPUTE_BUDGET_PROGRAM_ID, parse_solana_message},
    },
};
use dsig_solana_wire::claim_run::dg;

/// Offsets in the bare message bytes. Add eight for the book's SSQPLD01 prefix.
/// The program byte of the next instruction is exactly at `end`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cursor {
    pub program: usize,
    pub accounts: usize,
    pub data: usize,
    pub end: usize,
}

/// One untrusted opening. There is no call tape in this fragment.
#[derive(Clone, Debug)]
pub struct InstructionProof {
    pub cursor: Cursor,
    pub slots: Vec<SparseBoundarySlot>,
    pub proof: SparseRunProof,
}

/// Images in message order, before the fee.
/// The caller supplies the ledger prestate. No authority or state opening
/// is inferred from a signature on the message.
pub struct SignedMessage<'a> {
    pub chain: &'a Chain,
    pub message: &'a [u8],
    pub signature: &'a [u8; 64],
    pub before: &'a [Image],
    pub aside: &'a Aside,
}

impl<'a> SignedMessage<'a> {
    fn input(&self) -> Message<'a> {
        Message { chain: self.chain, message: self.message, before: self.before, aside: self.aside }
    }

    pub fn cursors(&self) -> Result<Vec<Cursor>, String> {
        let cursors = self.input().cursors()?;
        let payer = self.message[4..36].try_into().expect("parsed payer");
        if !signed_by(&payer, self.message, self.signature) {
            return Err("expected a signed message of this chain".into());
        }
        Ok(cursors)
    }

    /// Produce separate sparse proofs. A failed suffix drops the entire vector.
    pub fn prove(&self, seed: [u8; 32]) -> Result<Vec<InstructionProof>, String> {
        self.input().prove(&self.cursors()?, seed)
    }

    /// Verify from the signed bytes and prestate, without re-executing the guest.
    pub fn verify(&self, runs: &[InstructionProof]) -> Result<CheckedMessage, String> {
        let input = self.input();
        let walked = input.verify(&self.cursors()?, runs)?;
        let mut items = Vec::with_capacity(self.before.len());
        let transaction = input.project(&walked, message_salt(self.message), &mut items)?;
        Ok(CheckedMessage { transaction, items, after: walked.after, units: walked.units })
    }
}

// No public constructor or output: this is only the shared invocation walk.
// Each authorization path provides its own transaction salt and claim prefix.
#[derive(Clone, Copy)]
struct Message<'a> {
    chain: &'a Chain,
    message: &'a [u8],
    before: &'a [Image],
    aside: &'a Aside,
}

impl Message<'_> {
    /// Use the ledger parser, additionally enforcing the book's short lengths.
    /// The parser alone accepts overlong short_vecs. Check the original encoding
    /// at each cursor, including a nonzero high byte for lengths >= 128.
    fn cursors(&self) -> Result<Vec<Cursor>, String> {
        let m = self.message;
        let Some(&[1, 0, ro, n]) = m.first_chunk::<4>() else {
            return Err("expected one writable signer".into());
        };
        if !(2..128).contains(&n) || ro >= n || m.len() >= 1 << 16 {
            return Err("unsupported message header".into());
        }
        let msg = parse_solana_message(m)?;
        // A key may have many positions within instructions, but exactly
        // one position in the transaction table, with one set of flags.
        if msg.static_keys.iter().enumerate().any(|(i, k)| msg.static_keys[..i].contains(k)) {
            return Err("duplicate static key".into());
        }
        let mut at = 4 + 32 * usize::from(n) + 32;
        let count = msg.instructions.len();
        if !(1..=8).contains(&count) || m.get(at) != Some(&(count as u8)) {
            return Err("expected 1..8 top-level instructions".into());
        }
        at += 1;
        let mut out = Vec::with_capacity(count);
        for ix in &msg.instructions {
            let key = msg.static_keys.get(usize::from(ix.program_idx)).ok_or("program index")?;
            if *key == self.chain.programs.token || *key == COMPUTE_BUDGET_PROGRAM_ID
                || !self.chain.programs.deployed.iter().any(|(k, _)| k == key)
            {
                return Err("expected a chain sBPF program".into());
            }
            let accounts = at + 2;
            if ix.accounts.len() >= 128 || ix.accounts.iter().any(|&i| i >= n)
                || m.get(at + 1) != Some(&(ix.accounts.len() as u8))
            {
                return Err("invalid instruction accounts".into());
            }
            let len = accounts + ix.accounts.len();
            let size = ix.data.len();
            let width = if size < 128 { 1 } else { 2 };
            if size >= 1 << 14 || (width == 1 && m[len] != size as u8)
                || (width == 2 && m[len..len + 2] != [size as u8 | 128, (size >> 7) as u8])
            {
                return Err("noncanonical instruction length".into());
            }
            let data = len + width;
            let end = data + size;
            out.push(Cursor { program: at, accounts, data, end });
            at = end;
        }
        if at != m.len() || !self.chain.names(m) {
            return Err("expected a message of this chain".into());
        }
        Ok(out)
    }

    fn check_inputs(&self) -> Result<(), String> {
        let chain = self.chain;
        if !chain.programs.reserved.native.is_empty() || chain.programs.deployed.iter().any(|(_, p)| p.is_native()) {
            return Err("need a separate opening for a program deployed here".into());
        }
        let named = evidence::ledger_accounts(chain, self.message, &[])?;
        if !named.iter().copied().eq(self.before.iter().map(|a| a.pubkey))
            || self.before.iter().any(|a| a.executable)
            || self.before.first().is_none_or(|a| a.pubkey != self.message[4..36] || a.owner != [0; 32] || !a.data.is_empty())
            || !self.aside.brought.is_empty() || self.aside.marks.keys().any(|k| !named.contains(k))
        {
            return Err("expected wallet payer and ordered ledger images".into());
        }
        Ok(())
    }

    // Only these two internal paths can answer a run. Never expose a callback
    // that could return arbitrary post-state in place of a checked invocation.
    fn walk(
        &self,
        cursors: &[Cursor],
        mut run: impl FnMut(usize, &SbpfShardInput, &SparseProgramImage) -> Result<Vec<SparseBoundarySlot>, String>,
    ) -> Result<Walked, String> {
        let chain = self.chain;
        opening(chain).map_err(|e| format!("{e:?}"))?;
        self.check_inputs()?;
        let mut seen = 0;
        let walked = evidence::walk(chain, self.message, self.before, self.aside, &Default::default(), &mut |i, t, ix| {
            if i != seen || i >= cursors.len() {
                return Err("skipped a top-level instruction".into());
            }
            let (_, p) = chain.programs.deployed.iter().find(|(k, _)| *k == t.keys[ix.program]).ok_or("missing program")?;
            if !matches!(p.version(), SbpfVersion::V0 | SbpfVersion::V3) {
                return Err("unsupported sBPF version".into());
            }
            let (mut input, sr) = p.start(t, ix, INSTRUCTION_UNITS, Some(&chain.programs.rent)).map_err(|e| format!("{e:?}"))?;
            input.layout.gaps = p.version() == SbpfVersion::V0;
            input.layout.stack_len = legacy_stack_len(p);
            let slots = run(i, &input, p.sparse_image()).map_err(|e| format!("instruction {i}: {e}"))?;
            let post = slots.iter().map(|s| (s.addr, s.post_val)).collect();
            let mut next = t.clone();
            cpi::deserialize(&mut next, ix, &sr, &cpi::input_after(&sr, &post)).map_err(|e| format!("{e:?}"))?;
            seen += 1;
            Ok(next)
        })?;
        if seen != cursors.len() || walked.fee != 5000 || walked.marks != self.aside.marks
            || !walked.exits.is_empty() || !walked.gone.is_empty()
        {
            return Err("unexpected transaction effects".into());
        }
        Ok(walked)
    }

    fn prove(&self, cursors: &[Cursor], seed: [u8; 32]) -> Result<Vec<InstructionProof>, String> {
        let mut runs = Vec::with_capacity(cursors.len());
        self.walk(cursors, |i, input, image| {
            let entropy = digest50(b"solana-squared.instructions/v1", &[&seed, self.message, &(i as u64).to_le_bytes()]);
            let (proof, trace) = sbpf::prove_sparse_run(input, image, self.chain.profile, *entropy.first_chunk().unwrap())
                .map_err(|e| format!("{e:?}"))?;
            if trace.exit_code != 0 || !sbpf::recorded_calls(&trace).is_empty() {
                return Err("expected success without recorded calls".into());
            }
            runs.push(InstructionProof { cursor: cursors[i], slots: trace.slots.clone(), proof });
            Ok(trace.slots)
        })?;
        Ok(runs)
    }

    fn verify(&self, cursors: &[Cursor], runs: &[InstructionProof]) -> Result<Walked, String> {
        if !runs.iter().map(|r| r.cursor).eq(cursors.iter().copied()) {
            return Err("wrong instruction count or byte order".into());
        }
        let mut units = 0;
        let walked = self.walk(cursors, |i, input, image| {
            let r = &runs[i];
            let used = r.proof.public_io.cu_used;
            if used > INSTRUCTION_UNITS || !r.slots.windows(2).all(|p| p[0].addr < p[1].addr)
                || r.slots.iter().any(|s| s.addr % 8 != 0 || s.pre_val != input.initial_ram.get(&s.addr).copied().unwrap_or(0))
            {
                return Err("invalid budget or memory at entry".into());
            }
            let expected = SparsePublicIo {
                version: input.version,
                prog_digest: image.digest(&input.layout),
                init_regs_digest: sbpf::compute_sbpf_init_regs_digest(&input.initial_regs, &input.layout, input.sys.stack_height),
                words_digest: sbpf::touched_digest(&r.slots),
                words: r.slots.len() as u64,
                exit_code: 0,
                cu_used: used,
                calls_digest: sbpf::tape_digest(&[]),
                salt: [0; 4],
            };
            sbpf::verify_sparse_run(&expected, &r.proof, self.chain.profile).map_err(|e| format!("{e:?}"))?;
            units += used;
            Ok(r.slots.clone())
        })?;
        Ok(Walked { units, ..walked })
    }

    // Only the initial and final images enter the ledger.
    fn project(&self, walked: &Walked, salt: Root, items: &mut Vec<EvItem>) -> Result<Transaction, String> {
        let mut transaction = Transaction { salt, fee: walked.fee, ..Default::default() };
        if !self.before.iter().map(|a| a.pubkey).eq(walked.after.iter().map(|a| a.pubkey)) {
            return Err("account order changed".into());
        }
        for (a, b) in self.before.iter().zip(&walked.after) {
            let key = dg(&a.pubkey);
            let old = Some(evidence::step_account_of(a, &self.aside.marks)?);
            let new = evidence::step_account_of(b, &walked.marks)?;
            transaction.writes.push((key, new.clone()));
            items.push(EvItem::Write { key, old, new });
        }
        Ok(transaction)
    }
}

/// One candidate directly signed transaction and its evidence. No prefix constructor.
pub struct CheckedMessage {
    transaction: Transaction,
    items: Vec<EvItem>,
    after: Vec<Image>,
    units: u64,
}

impl CheckedMessage {
    pub fn transaction(&self) -> &Transaction { &self.transaction }
    pub fn after(&self) -> &[Image] { &self.after }
    pub fn units(&self) -> u64 { self.units }

    pub fn claim(&self, slot: u64) -> Claim {
        Claim::Evidence {
            tx: self.transaction.digest(),
            fee: self.transaction.fee,
            items: self.items.clone(),
            slot,
        }
    }
}
