// SPDX-License-Identifier: AGPL-3.0-or-later

#[path = "sbpf_posted_pair/fixture.rs"]
mod fixture;

use dsig_solana_wire::{bridge_vault as vault, claim_run::dg, keccak::HostKeccak256};
use ed25519_dalek::{Signer, SigningKey};
use fixture::{BALANCE, COUNTER, CREDIT, Case};
use panzk_ledger::{
    sbpf_instructions::{Cursor, InstructionProof, SignedMessage, posted::PostedPair},
    solana_squared::{
        evidence::{INSTRUCTION_UNITS, Proof, step_account_of},
        step::{
            Batch, chain,
            claims::{self, Claim, EvItem},
            closed::custody_span::span_crossing_of,
            sbpf_evidence_book::PostedRun,
        },
    },
};

#[test]
fn paid_pair_and_ledger() {
    let c = Case::new(7);
    let pair = c.pair().unwrap();
    let runs = pair.prove([7; 32]).unwrap();
    let mut batch = c.batch();
    let mut replay = batch.ledger().clone();
    let payer = c.record.l2_recipient;
    let checked = pair.append(&mut batch, &runs).unwrap();
    let tx = checked.transaction();
    assert_eq!(checked.cursors(), &[
        Cursor { program: 133, accounts: 135, data: 138, end: 139 },
        Cursor { program: 139, accounts: 141, data: 145, end: 146 },
    ]);
    assert_eq!(checked.message().len(), 146);
    assert_eq!(runs.len(), 2);
    assert_eq!(checked.instruction_units(), [328, 130]);
    assert_eq!(checked.units(), 458);
    assert_eq!(tx.salt, dg(&c.record.payload_hash));
    assert_ne!(tx.salt, claims::message_salt(&c.message));
    assert!(tx.legs.is_empty() && tx.exits.is_empty());
    assert_eq!(tx.fee, 5000);
    assert_eq!(tx.writes.len(), 2);
    assert_eq!(batch.deposits(), &[span_crossing_of(&c.record)]);
    assert!(batch.exits().is_empty());
    assert_eq!(batch.claims(), std::slice::from_ref(checked.claim()));
    let Claim::Evidence { tx: digest, slot: 1, fee: 5000, items } = checked.claim() else { panic!() };
    assert_eq!(*digest, tx.digest());
    assert!(batch.ledger().is_done(digest));
    assert_eq!(batch.ledger().inbox, 3);
    assert_eq!(batch.ledger().fees, 5000);
    assert_eq!(batch.ledger().vault, replay.vault + CREDIT);
    assert_eq!(checked.after()[0].lamports, BALANCE - 5000);
    assert_eq!(checked.after()[1].lamports, BALANCE);
    assert_eq!(checked.after()[1].data, [&payer[..], &7u64.to_le_bytes()].concat());
    assert_eq!(items.len(), 3);
    assert_eq!(items[0], EvItem::Posted);
    for (i, key) in [dg(&payer), dg(&COUNTER)].into_iter().enumerate() {
        let old = Some(step_account_of(&c.before[i], &c.aside.marks).unwrap());
        let new = step_account_of(&checked.after()[i], &c.aside.marks).unwrap();
        assert_eq!(batch.ledger().get(&key), Some(&new));
        assert_eq!(tx.writes[i], (key, new.clone()));
        assert_eq!(items[i + 1], EvItem::Write { key, old, new });
    }

    // Execute the actual transaction and check its independent runtime proofs.
    let (actual, _, walked) = claims::solana_run(
        &c.chain, c.message.clone(), vec![], c.before.to_vec(), &c.aside, vec![],
    ).unwrap();
    assert_eq!((actual.fee, &actual.writes), (tx.fee, &tx.writes));
    assert_eq!(walked.ports.len(), 1);
    assert_eq!(walked.after, checked.after());
    assert_eq!(walked.units, checked.units());
    let (_, proof, after) = claims::solana_transaction(
        &c.chain, c.message.clone(), vec![], c.before.to_vec(), &c.aside, vec![], [49; 32],
    ).unwrap();
    assert_eq!(after, checked.after());
    let Proof::Solana(mut proof) = proof else { panic!() };
    checked.check_runtime(&proof).unwrap();
    let mut tampered = checked.claim().clone();
    let Claim::Evidence { items, .. } = &mut tampered else { panic!() };
    items.swap(1, 2);
    assert!(claims::check_posted(&c.chain, &c.record, &tampered, &proof).is_err());

    // The same execution can be checked under a direct signature, but the two
    // authorizations cannot be substituted for one another.
    let signature = SigningKey::from_bytes(&[0x61; 32]).sign(&c.message).to_bytes();
    let direct = SignedMessage {
        chain: &c.chain, message: &c.message, signature: &signature, before: &c.before, aside: &c.aside,
    }.verify(&runs).unwrap();
    assert_ne!(direct.transaction().digest(), *digest);
    assert!(claims::check_posted(&c.chain, &c.record, &direct.claim(1), &proof).is_err());
    proof.signatures.push(signature);
    assert!(checked.check_runtime(&proof).is_err());

    // The step really executes, records this one outstanding claim, and its
    // published tape recovers the same post-root without any guest execution.
    let statement = batch.run().unwrap().statement;
    assert_eq!(statement.outs[0], 2); // one call credit and one transaction
    assert_eq!(statement.outs[1..5], chain(&[checked.claim().digest(batch.instance()).unwrap()]));
    replay.replay(&batch.proving_tape().published()).unwrap();
    assert_eq!(replay.root(), statement.settled_root);
    eprintln!(
        "bytes {} proof (CU, words, bytes) {:?} units {} credit {} fee {} writes {} claims {} payer {} counter {} inbox {}",
        checked.message().len(),
        runs.iter().map(|r| (r.proof.public_io.cu_used, r.slots.len(), r.proof.proof_byte_len())).collect::<Vec<_>>(),
        walked.units, CREDIT, tx.fee, tx.writes.len(), batch.claims().len(),
        walked.after[0].lamports, walked.after[1].lamports, replay.inbox,
    );

    // Replay once at the old position and once with the same payload honestly
    // re-posted at a new position. The latter hits the completed transaction set.
    refused(&pair, &mut batch, &runs);
    let mut again = c.clone();
    again.record.seq += 1;
    again.link.prev = c.link.next;
    again.reanchor();
    let reason = refused(&again.pair().unwrap(), &mut batch, &runs);
    assert!(reason.contains("Place"), "{reason}");
}

fn refused(pair: &PostedPair<'_>, batch: &mut Batch, runs: &[InstructionProof]) -> String {
    let original = batch.proving_tape();
    let reason = pair.append(batch, runs).err().expect("refusal");
    assert_eq!(batch.proving_tape(), original, "leaked effects on {reason}");
    reason
}

#[test]
fn refusal_is_atomic() {
    let c = Case::new(7);
    let pair = c.pair().unwrap();
    let mut runs = pair.prove([8; 32]).unwrap();
    let mut batch = c.batch();
    refused(&pair, &mut batch, &runs[..1]);
    runs.swap(0, 1);
    refused(&pair, &mut batch, &runs);
    // Relabelling the two proofs with the right offsets cannot repair the swap.
    let (first, second) = (runs[1].cursor, runs[0].cursor);
    (runs[0].cursor, runs[1].cursor) = (first, second);
    refused(&pair, &mut batch, &runs);
    runs.swap(0, 1);
    (runs[0].cursor, runs[1].cursor) = (first, second);
    let used = runs[1].proof.public_io.cu_used;
    runs[1].proof.public_io.cu_used = INSTRUCTION_UNITS + 1;
    refused(&pair, &mut batch, &runs);
    runs[1].proof.public_io.cu_used = used + 1;
    refused(&pair, &mut batch, &runs);
    runs[1].proof.public_io.cu_used = used;
    runs[0].slots[0].post_val ^= 1;
    refused(&pair, &mut batch, &runs);
    runs[0].slots[0].post_val ^= 1;

    // Independently authorized mutations with the original proof pair.
    let mut wrong = c.clone();
    wrong.message.swap(first.data, second.data);
    wrong.reanchor();
    refused(&wrong.pair().unwrap(), &mut batch, &runs);
    let mut readonly = c.clone();
    readonly.message[2] = 2;
    readonly.reanchor();
    refused(&readonly.pair().unwrap(), &mut batch, &runs);
    let mut caller = c.clone();
    caller.message[second.accounts + 1] = 1;
    caller.reanchor();
    refused(&caller.pair().unwrap(), &mut batch, &runs);
    let mut underpaid = c.clone();
    underpaid.record.amount -= 1;
    underpaid.reanchor();
    let reason = refused(&underpaid.pair().unwrap(), &mut batch, &runs);
    assert!(reason.contains("credit"), "{reason}");

    let failed = Case::new(0);
    let bad = failed.pair().unwrap();
    assert!(bad.prove([9; 32]).unwrap_err().contains("instruction 1"));
    assert!(claims::solana_run(
        &failed.chain, failed.message.clone(), vec![], failed.before.to_vec(), &failed.aside, vec![],
    ).is_err());
    refused(&bad, &mut batch, &runs[..1]);
    let reason = refused(&bad, &mut batch, &runs);
    assert!(reason.contains("instruction 1"), "{reason}");
    assert_eq!(batch.ledger().get(&dg(&COUNTER)), Some(&step_account_of(&c.before[1], &c.aside.marks).unwrap()));
    assert!(batch.claims().is_empty() && batch.deposits().is_empty());

    // No refusal poisoned the next append. A real singleton book replay of
    // the first call must never stand in for the posted pair.
    let checked = pair.append(&mut batch, &runs).unwrap();
    let mut prefix = c.message[..first.end].to_vec();
    prefix[first.program - 1] = 1;
    let singleton = PostedRun::reexecute(&c.chain, &prefix, &c.before, &c.aside).unwrap();
    assert!(checked.check_book(&singleton).is_err());
}

// Negative controls can supply a fresh commitment even for inputs the vault
// would reject. The receiving adapter still checks the message independently.
impl Case {
    fn reanchor(&mut self) {
        let r = &mut self.record;
        r.payload_hash = vault::inbox_payload_hash_v3(&HostKeccak256, &self.message);
        self.link.next = vault::inbox_chain_link_v3(
            &HostKeccak256, &self.link.prev, r.seq, r.posted_slot, &r.mint, r.amount,
            &r.refund_to, &r.l2_recipient, r.kind, r.decimals, &r.payload_hash,
        );
        r.chain = self.link.next;
    }
}

#[test]
fn authenticated_entry() {
    let mut c = Case::new(7);
    let r = c.record;
    let link = c.link;
    c.record.refund_to[0] ^= 1;
    assert!(c.pair().is_err());
    c.reanchor();
    c.link.next = link.next; // a self-consistent new record under the old trusted head
    assert!(c.pair().is_err());
    c.record = r;
    c.link = link;
    c.link.prev[0] ^= 1;
    assert!(c.pair().is_err());
    c.link = link;
    c.link.vault[0] ^= 1;
    assert!(c.pair().is_err());
    c.link = link;
    c.link.l1_ref_slot = r.posted_slot - 1;
    assert!(c.pair().is_err());
    c.link = link;
    c.message[145] ^= 1;
    assert!(c.pair().is_err());
    c.message[145] ^= 1;
    for bad in [
        vault::InboxRecordV3 { kind: vault::INBOX_KIND_DEPOSIT, ..r },
        vault::InboxRecordV3 { mint: [1; 32], ..r },
        vault::InboxRecordV3 { decimals: 1, ..r },
        vault::InboxRecordV3 { amount: 0, ..r },
        vault::InboxRecordV3 { l2_recipient: r.refund_to, ..r },
    ] {
        c.record = bad;
        c.reanchor();
        assert!(c.pair().is_err());
    }
    c.record = r;
    c.message[100] ^= 1; // first lifetime byte
    c.reanchor();
    assert!(c.pair().is_err());
    c.message[100] ^= 1;
    c.message[0] = 2;
    c.reanchor();
    assert!(c.pair().is_err());
    c.message[0] = 1;
    c.message[2] = 0; // writable program
    c.reanchor();
    assert!(c.pair().is_err());
    c.message[2] = 1;
    let mut sysvar = c.clone();
    let instructions = solana_address::Address::from_str_const("Sysvar1nstructions1111111111111111111111111");
    sysvar.message[36..68].copy_from_slice(instructions.as_ref());
    sysvar.reanchor();
    assert!(sysvar.pair().is_err());
    c.message[132] = 1;
    c.message.truncate(139);
    c.reanchor();
    assert!(c.pair().is_err());
}
