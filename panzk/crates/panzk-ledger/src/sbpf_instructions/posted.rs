// SPDX-License-Identifier: AGPL-3.0-or-later
//! One paid V3 entry, two ordered legacy sBPF invocations and one ledger call.
//!
//! The caller supplies the authenticated queue boundaries from the local vault.
//! Neither an execution proof nor a signature on a message supplies those roots.
//! This checks a batch append. The resulting evidence claim still has to be
//! discharged by the closing book before custody settlement.

use super::{Aside, Chain, Claim, Cursor, EvItem, Image, InstructionProof, Message, Transaction, cpi, dg, opening};
use crate::{
    solana_slot::partial_zk::check_conservation_steps,
    solana_squared::{
        evidence::SolanaProof,
        solana_key,
        step::{Batch, LIMIT, claims, closed::custody_span::span_crossing_of, sbpf_evidence_book::PostedRun},
    },
};
use dsig_solana_wire::{bridge_vault::{self as vault, InboxRecordV3}, claim_run::TOKEN_2022, keccak::HostKeccak256};

/// Trusted context, obtained independently of the submitted record and proofs.
/// `next` is the vault's commitment just after this entry, not a copy of an
/// untrusted record's `chain` field.
#[derive(Clone, Copy, Debug)]
pub struct InboxLink {
    pub vault: [u8; 32],
    pub prev: [u8; 32],
    pub next: [u8; 32],
    pub l1_ref_slot: u64,
}

/// The execution shape shared by the V3 adapter and local book replay.
/// Parsing the two cursors establishes no inbox link or ledger credit.
pub(crate) fn pair_cursors(
    chain: &Chain, message: &[u8], before: &[Image], aside: &Aside,
) -> Result<[Cursor; 2], String> {
    if message.len() > vault::MAX_INBOX_V3_PAYLOAD {
        return Err("oversized V3 payload".into());
    }
    let input = Message { chain, message, before, aside };
    let cursors: [Cursor; 2] = input.cursors()?.try_into().map_err(|_| "expected two top-level instructions")?;
    input.check_inputs()?;
    // The pair book projects every key except its single read-only program.
    // Each invocation has a copied input, without the instructions sysvar.
    let program = message[cursors[0].program];
    let n = usize::from(message[3]);
    let keys = message[4..4 + 32 * n].as_chunks::<32>().0;
    if !cpi::on_curve(&keys[0]) || aside.marks.contains_key(&keys[0]) {
        return Err("expected an unmarked wallet payer".into());
    }
    // Sysvar1nstructions1111111111111111111111111 (Vault.SealedQueue.instructionsKey).
    const INSTRUCTIONS: [u64; 4] = [0x66d17b1817d5a706, 0xc0c2fd5504d4da35, 0xa57556218fc624c1, 0x000000085fcbbadb];
    if message[cursors[1].program] != program || usize::from(program) + usize::from(message[2]) < n
        || keys[usize::from(program)] == TOKEN_2022
        || before.len() != n - 1 || keys.iter().any(|key| dg(key) == INSTRUCTIONS)
    {
        return Err("expected one read-only program and its ledger accounts".into());
    }
    Ok(cursors)
}

/// A message authorized by the queue. No ledger effects until [Self::append].
#[derive(Clone, Copy)]
pub struct PostedPair<'a> {
    input: Message<'a>,
    record: &'a InboxRecordV3,
    cursors: [Cursor; 2],
}

impl<'a> PostedPair<'a> {
    /// Images are in message order, after credit and before the single fee.
    /// The ledger supplies the authoritative old values at append time.
    pub fn new(
        chain: &'a Chain, link: InboxLink, record: &'a InboxRecordV3, message: &'a [u8],
        before: &'a [Image], aside: &'a Aside,
    ) -> Result<Self, String> {
        let r = record;
        if chain.id != solana_key(&link.vault) || r.posted_slot > link.l1_ref_slot
            || r.chain != link.next || r.chain != vault::inbox_chain_link_v3(
                &HostKeccak256, &link.prev, r.seq, r.posted_slot, &r.mint, r.amount,
                &r.refund_to, &r.l2_recipient, r.kind, r.decimals, &r.payload_hash,
            )
        {
            return Err("wrong vault, slot or authenticated inbox link".into());
        }
        if r.kind != vault::INBOX_KIND_FORCED_PUBLIC_TX || r.mint != [0; 32] || r.decimals != 0
            || !(1..LIMIT).contains(&r.amount)
            || vault::message_signers(message) != Some(&[r.l2_recipient][..])
        {
            return Err("expected a paid native V3 message of one wallet".into());
        }
        let cursors = pair_cursors(chain, message, before, aside)?;
        if r.payload_hash != vault::inbox_payload_hash_v3(&HostKeccak256, message) {
            return Err("another V3 payload".into());
        }
        let input = Message { chain, message, before, aside };
        Ok(Self { input, record, cursors })
    }

    /// Prove both invocations or return no proofs. The proofs alone convey no authority.
    pub fn prove(&self, seed: [u8; 32]) -> Result<Vec<InstructionProof>, String> {
        self.input.prove(&self.cursors, seed)
    }

    /// Check the complete ordered execution, then compare its one claim to the
    /// actual step outputs, including every preimage after the ledger credits the
    /// payer. A failed comparison restores the ledger, tape and crossing together.
    pub fn append(&self, batch: &mut Batch, runs: &[InstructionProof]) -> Result<CheckedPair<'a>, String> {
        let r = self.record;
        let instance = opening(self.input.chain).map_err(|e| format!("{e:?}"))?.instance();
        if batch.instance() != &instance || batch.ledger().inbox != r.seq {
            return Err("another ledger or inbox position".into());
        }
        if batch.ledger().get(&dg(&r.l2_recipient)).is_none() {
            return Err("expected an existing paying wallet".into());
        }
        let walked = self.input.verify(&self.cursors, runs)?;
        check_conservation_steps(&walked.ports)?;
        let mut items = vec![EvItem::Posted];
        let transaction = self.input.project(&walked, dg(&r.payload_hash), &mut items)?;
        let slot = batch.ledger().slot;
        let claim = Claim::Evidence { tx: transaction.digest(), fee: transaction.fee, items, slot };
        let start = batch.claims().len();
        let deposit = batch.deposits().len();
        batch.try_append(|b| -> Result<(), String> {
            b.call(dg(&r.l2_recipient), r.amount, dg(&r.refund_to), &transaction)
                .map_err(|e| format!("posted call: {e:?}"))?;
            if &b.claims()[start..] != std::slice::from_ref(&claim) || b.deposits()[deposit..] != [span_crossing_of(r)] {
                return Err("posted credit or ledger images differ from the proved message".into());
            }
            Ok(())
        })?;
        Ok(CheckedPair {
            pair: *self, transaction, claim, after: walked.after,
            units: std::array::from_fn(|i| runs[i].proof.public_io.cu_used),
        })
    }
}

/// Verified inputs and the single evidence claim left in the batch. No
/// constructor from a signed transaction, from a prefix or from supplied writes.
pub struct CheckedPair<'a> {
    pair: PostedPair<'a>,
    transaction: Transaction,
    claim: Claim,
    after: Vec<Image>,
    units: [u64; 2],
}

impl CheckedPair<'_> {
    pub fn chain(&self) -> &Chain { self.pair.input.chain }
    pub fn message(&self) -> &[u8] { self.pair.input.message }
    pub fn before(&self) -> &[Image] { self.pair.input.before }
    pub fn aside(&self) -> &Aside { self.pair.input.aside }
    pub fn cursors(&self) -> &[Cursor; 2] { &self.pair.cursors }
    pub fn after(&self) -> &[Image] { &self.after }
    pub fn transaction(&self) -> &Transaction { &self.transaction }
    pub fn claim(&self) -> &Claim { &self.claim }
    pub fn instruction_units(&self) -> [u64; 2] { self.units }
    pub fn units(&self) -> u64 { self.units.iter().sum() }

    /// Match the conventional runtime proof (its own stack layout and fee
    /// proof) against this exact posted claim. No recorded calls or signatures.
    pub fn check_runtime(&self, proof: &SolanaProof) -> Result<(), String> {
        if proof.message != self.message() || proof.before != self.before()
            || proof.runs.len() != 2 || self.units.iter().enumerate().any(|(i, &units)| {
                proof.runs.get(&i).is_none_or(|p| !p.calls.is_empty() || p.proof.public_io.cu_used != units)
            })
        {
            return Err("runtime inputs or per-instruction units differ".into());
        }
        claims::check_posted(self.chain(), self.pair.record, self.claim(), proof)
    }

    /// Compare one book replay of the entire message. This only joins the
    /// inputs to the book. The book itself must still run and verify.
    pub fn check_book(&self, run: &PostedRun) -> Result<(), String> {
        let Claim::Evidence { slot, .. } = &self.claim else { return Err("expected evidence".into()) };
        if run.pair_units() != Some(self.units) {
            return Err("book replay has different per-instruction units".into());
        }
        if run.claim(*slot) != self.claim || run.transaction().salt != self.transaction.salt {
            return Err("book replay of another posted claim".into());
        }
        run.check_capture(self.units(), 0, self.after()).map_err(|e| format!("{e:?}"))
    }
}
