// SPDX-License-Identifier: AGPL-3.0-or-later
//! Force-window receipts over an already closed span. The key digest is
//! compiled into the book with ssq-closing-emit --custody-wrap.

use super::super::{
    Batch, FUEL, Ledger, StepError, ZERO,
    closed::{
        Opening,
        custody::{crossing_of, leaf_of},
    },
    fold::{Child, Keys},
    last_wire::{LastOpening, LastWireProof},
};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::solana_squared::solana_key;
use dsig_solana_wire::{
    bridge_vault::{self as vault, InboxRecordV3, SettleStatementV3},
    claim_run::dg,
    keccak::HostKeccak256,
    ledger_run::{self as wire, Crossing, bytes, carried},
};

pub use super::super::claims::check_posted;

pub fn enters(record: &InboxRecordV3) -> Crossing {
    if record.mint == [0; 32] && record.kind == vault::INBOX_KIND_FORCED_PUBLIC_TX {
        Crossing {
            to: dg(&record.l2_recipient),
            n: record.amount,
            kind: wire::CALL,
            data: carried(&dg(&record.refund_to), &dg(&record.payload_hash)),
        }
    } else {
        crossing_of(record)
    }
}

fn extra(record: &InboxRecordV3, exits: &[Crossing]) -> u64 {
    u64::from(enters(record).kind == wire::CALL && !exits.iter().any(|x| x.kind == wire::BACK && x.data == [record.seq, 0, 0, 0]))
}

pub struct CustodyWrap<'a> {
    pub before: &'a Ledger,
    pub opening: Opening,
    pub vault: [u8; 32],
    pub records: &'a [InboxRecordV3],
    pub previous: [u8; 32],
    pub reference_slot: u64,
    pub child: &'a Child,
}

impl CustodyWrap<'_> {
    /// Compare the full statement before invoking the (more expensive)
    /// child verifier. The emitted region repeats these checks on its wires.
    pub fn statement(&self) -> Result<SettleStatementV3, StepError> {
        let c = self.child;
        let s = c.statement();
        if self.opening.id != solana_key(&self.vault)
            || s.pre_root != self.before.root()
            || s.args.get(..4) != Some(self.opening.instance().as_slice())
            || !c.claims.is_empty()
            || s.outs.len() != 13
            || s.outs[1..5] != ZERO
        {
            return Err(StepError::Shape("custody needs a closed span of this vault"));
        }
        if self.records.is_empty()
            || self.records.len() != c.deposits.len()
            || c.exits.len() > vault::MAX_EXITS_V3
            || self.records.len() > u32::MAX as usize
        {
            return Err(StepError::Shape("wrong custody prefix or exit count"));
        }
        let mut inbox = self.before.inbox;
        let mut acts = 0;
        let mut chain = self.previous;
        for (r, x) in self.records.iter().zip(&c.deposits) {
            if r.seq != inbox || r.posted_slot > self.reference_slot || enters(r) != *x {
                return Err(StepError::Shape("entry outside the custody prefix"));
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
            inbox = inbox.checked_add(1).ok_or(StepError::Shape("full inbox"))?;
            acts += 1 + extra(r, &c.exits);
        }
        if s.outs[0] != acts {
            return Err(StepError::Shape("force window permits only inbox actions"));
        }
        let leaves: Vec<_> = c.exits.iter().map(leaf_of).collect();
        let total = leaves
            .iter()
            .filter(|x| x.mint == [0; 32])
            .try_fold(0u64, |n, x| n.checked_add(x.amount))
            .ok_or(StepError::Shape("exit sum overflow"))?;
        Ok(SettleStatementV3 {
            instance_id: self.vault,
            pre_root: bytes(&s.pre_root),
            post_root: bytes(&s.settled_root),
            next_committee_or_enc_update: [0; 32],
            exits_merkle_root: vault::exit_v3_root(&HostKeccak256, &self.vault, &leaves),
            exits_count: leaves.len() as u32,
            exits_sol_total: total,
            proved_committee_root: [0; 32],
            consumed_inbox_chain: chain,
            consumed_to: inbox,
            l1_ref_slot: self.reference_slot,
        })
    }

    fn arena(&self, keys: &Keys) -> Result<Vec<u64>, StepError> {
        let child = self.child;
        if child.key == super::super::fold::ORDERS_KEY || child.key == super::super::fold::RIGHTS_KEY || child.key >= super::FIRST {
            return Err(StepError::Shape("not a span descriptor"));
        }
        let desc = keys.get(child.key).ok_or(StepError::Shape("no such child key"))?;
        let mut a = Batch::new(self.opening.instance(), self.before).tape;
        a[19] = 10;
        a.extend(self.opening.words());
        let meta = a.len();
        a.resize(meta + 22, 0);
        let rtape = a.len() as u64 / 2;
        for r in self.records {
            a.extend([r.seq, r.posted_slot]);
            a.extend(dg(&r.mint));
            a.extend([r.amount, InboxRecordV3::kind_and_decimals_u64(r.kind, r.decimals)]);
            a.extend(dg(&r.refund_to));
            a.extend(dg(&r.l2_recipient));
            a.extend(dg(&r.payload_hash));
        }
        let xtape = a.len() as u64 / 2;
        for x in &child.exits {
            a.extend(x.to);
            a.extend(x.data);
            a.extend([x.n, x.kind]);
        }
        a.resize(a.len().next_multiple_of(4), 0);
        let first = a.len() as u64 / 2;
        let names = keys.names();
        a.extend_from_slice(names.as_flattened());
        let base = desc.append_main_block(&mut a, &child.proof.streams()?)?;
        a[meta..meta + 6].copy_from_slice(&[
            self.records.len() as u64,
            child.exits.len() as u64,
            self.reference_slot,
            rtape,
            xtape,
            0,
        ]);
        a[meta + 6..meta + 10].copy_from_slice(&dg(&self.previous));
        a[meta + 18..meta + 22].copy_from_slice(&[base, child.key as u64, first, names.len() as u64]);
        Ok(a)
    }

    pub fn run(&self, program: &SemVmProgram, keys: &Keys) -> Result<SemExecution, StepError> {
        let receipt = self.statement()?;
        if program.state_abi() != Some(StateAbi { nargs: 4, nouts: 20 }) {
            return Err(StepError::Shape("wrong custody ABI"));
        }
        let exec = program.execute_with_args(9, 0, 0, &dg(&self.vault), FUEL, self.before.root(), self.arena(keys)?)?;
        let s = &exec.statement;
        let words = receipt.to_words();
        if s.outcome != SemOutcome::Ok
            || s.args[..] != words[..4]
            || s.pre_root[..] != words[4..8]
            || s.settled_root[..] != words[8..12]
            || s.outs[..] != words[12..]
        {
            return Err(StepError::Refused);
        }
        Ok(exec)
    }

    pub fn prove(
        &self,
        program: &'static SemVmProgram,
        keys: &Keys,
        room: &SemTileCounts,
        opening: LastOpening,
        seed: [u8; 32],
    ) -> Result<LastWireProof, StepError> {
        Ok(LastWireProof::of(program, self.run(program, keys)?, opening, room, seed)?)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn forced() -> InboxRecordV3 {
        InboxRecordV3 {
            seq: 4,
            posted_slot: 7,
            mint: [0; 32],
            amount: 9,
            kind: vault::INBOX_KIND_FORCED_PUBLIC_TX,
            refund_to: [11; 32],
            l2_recipient: [3; 32],
            decimals: 0,
            payload_hash: vault::inbox_payload_hash_v3(&HostKeccak256, &[7]),
            chain: [0; 32],
        }
    }

    #[test]
    fn call_or_refund_is_indexed_and_mint_takes_precedence() {
        let mut record = forced();
        let call = enters(&record);
        assert_eq!(call.kind, wire::CALL);
        assert_eq!(extra(&record, &[]), 1);
        assert_eq!(extra(&record, &[Crossing::given_back(dg(&record.refund_to), 9, 5)]), 1);
        assert_eq!(extra(&record, &[Crossing::given_back(dg(&record.refund_to), 9, 4)]), 0);
        record.payload_hash[0] ^= 1;
        assert_ne!(enters(&record), call);
        record.mint = [1; 32];
        assert!(enters(&record).is_token());
        assert_eq!(extra(&record, &[]), 0);
        record.mint = [0; 32];
        record.kind = vault::INBOX_KIND_FORCED_FLOW_ORDER;
        assert_eq!(enters(&record).kind, wire::VALUE);
    }

    #[test]
    fn malformed_payload_has_a_bound_refund_claim() {
        let mut record = forced();
        record.seq = 0;
        let mut batch = Batch::new([12; 4], &Ledger::default());
        let salt = dg(&record.payload_hash);
        batch
            .bounce(dg(&record.l2_recipient), record.amount, dg(&record.refund_to), salt)
            .unwrap();
        assert_eq!(batch.deposits, [enters(&record)]);
        assert_eq!(batch.exits, [Crossing::given_back(dg(&record.refund_to), 9, 0)]);
        assert_eq!(extra(&record, &batch.exits), 0);
        assert!(matches!(batch.claims(), [crate::solana_squared::step::claims::Claim::Stuck { what, .. }] if *what == salt));
    }
}

/// Run with a book emitted against this exact registry. The positive child
/// has no residual claims. A second registry and a corrupted proof must fail.
#[test]
#[ignore = "emits or reads SSQ_CUSTODY_WRAP_BOOK against the current verifier/keys.txt"]
fn wrap_checks_the_registry_and_child_streams() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../panzk-zkvm/artifacts/sem_vm/verifier");
    let keys = Keys::read(&dir).unwrap();
    let bytes = if let Some(path) = std::env::var_os("SSQ_CUSTODY_WRAP_BOOK") {
        std::fs::read(path).unwrap()
    } else {
        let emitter = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../lean/.lake/build/bin/ssq-closing-emit");
        assert!(
            emitter.exists(),
            "missing {} (build ssq-closing-emit or set SSQ_CUSTODY_WRAP_BOOK)",
            emitter.display()
        );
        let out_dir = std::env::temp_dir().join(format!("ssq_custody_wrap_test_{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&out_dir);
        std::fs::create_dir_all(&out_dir).unwrap();
        let status = std::process::Command::new(&emitter)
            .arg("--custody-wrap")
            .arg(&out_dir)
            .args(keys.digest().map(|w| w.to_string()))
            .status()
            .expect("run ssq-closing-emit --custody-wrap");
        assert!(status.success(), "ssq-closing-emit --custody-wrap failed");
        let bytes = std::fs::read(out_dir.join("solana_squared_custody_wrap.semstate")).unwrap();
        let _ = std::fs::remove_dir_all(&out_dir);
        bytes
    };
    let program = SemVmProgram::from_lean_state_book_bytes(&bytes).unwrap();
    let vault = [45; 32];
    let opening = Opening {
        id: solana_key(&vault),
        chain: [7; 50],
    };
    let record = InboxRecordV3 {
        seq: 0,
        posted_slot: 1,
        mint: [0; 32],
        amount: 123,
        kind: vault::INBOX_KIND_DEPOSIT,
        refund_to: [11; 32],
        l2_recipient: [3; 32],
        decimals: 0,
        payload_hash: vault::inbox_payload_hash_v3(&HostKeccak256, &[]),
        chain: [0; 32],
    };
    let recipient = dg(&record.l2_recipient);
    let account = crate::solana_squared::step::account(&[7; 4], &ZERO);
    let before = Ledger::genesis(vec![(recipient, account)], &[]).unwrap();
    let mut b = Batch::new(opening.instance(), &before);
    b.deposit_back(dg(&record.l2_recipient), record.amount, dg(&record.refund_to))
        .unwrap();
    let tape = b.proving_tape();
    let child = tape.prove_child("small", [18; 32]).unwrap();
    let records = [record];
    let wrap = CustodyWrap {
        before: &before,
        opening,
        vault,
        records: &records,
        previous: [0; 32],
        reference_slot: 2,
        child: &child,
    };
    let valid = wrap.run(&program, &keys).unwrap();
    assert_eq!(valid.statement.settled_root, b.ledger().root());
    let other = super::with_execution(keys.clone(), keys.orders().clone(), None).unwrap();
    assert!(wrap.run(&program, &other).is_err());
    let mut damaged = child.to_bytes();
    let mid = damaged.len() / 2;
    damaged[mid] ^= 1;
    if let Some(wrong) = Child::read(&damaged, &keys, &tape.told().unwrap()) {
        assert!(CustodyWrap { child: &wrong, ..wrap }.run(&program, &keys).is_err());
    }
}
