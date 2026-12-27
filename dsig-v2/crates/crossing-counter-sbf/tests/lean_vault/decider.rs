// SPDX-License-Identifier: AGPL-3.0-or-later
//! Feed the receipt written by decider.so directly to vault_node.so on both
//! LiteSVM account layouts. The sample circuit exercises the wire format.
//! It does not implement the ledger's transition relation.
use super::*;
use dsig_solana_wire::ssqbdec1::{self, Frame, HEADER, PROOF_PREFIX};
use node::{DECIDER_PROGRAM, metas, send_lean};

#[path = "../ssqbdec1/fixture.rs"]
mod fixture;
use fixture::{sample, sha};

const PROOF: Address = Address::new_from_array([0xD2; 32]);
const STATE: Address = Address::new_from_array([0xD3; 32]);
const STATE_LEN: usize = v::VERIFIED_RECEIPT_V3_MIN_LEN;

fn setup() -> Both {
    let mut b = node::both();
    let path = std::env::var("LEAN_DECIDER_SO")
        .unwrap_or_else(|_| format!("{}/artifacts/decider.so", env!("CARGO_MANIFEST_DIR")));
    let program = std::fs::read(&path).unwrap_or_else(|e| panic!("{path}: {e}"));
    for svm in [&mut b.lean, &mut b.older[1]] {
        svm.add_program(DECIDER_PROGRAM, &program).unwrap();
    }
    b.put(STATE, DECIDER_PROGRAM, 10_000_000, vec![0; STATE_LEN]);
    b
}

fn upload(b: &mut Both, frame: &Frame) -> [u8; 32] {
    let (c, witness) = sample(frame);
    let key = c.key_id(sha);
    let payload = c.prove(sha, key, frame, &witness).unwrap();
    ssqbdec1::verify(sha, key, frame, &payload).unwrap();
    let digest = sha(&payload[..HEADER]);
    b.put(PROOF, SYSTEM, 4_000_000_000, [&[0; PROOF_PREFIX][..], &payload].concat());
    digest
}

fn first(b: &Both) -> Vec<AccountMeta> {
    vec![ro(PROOF), rw(STATE), by(b.payer.pubkey())]
}

fn crank(b: &mut Both, status: u64) {
    let (accounts, call) = if status == 3 { (first(b), 1) } else { (vec![ro(PROOF), rw(STATE)], 3) };
    send_lean(b, DECIDER_PROGRAM, &[], accounts, vec![call], &[]).unwrap();
    assert_eq!(word(&b.get(&STATE).data, 0), status);
}

// The decider reports refusal with a deliberate load at a fixed address.
// Require that signal on each layout and rollback of the whole receipt.
fn refused(b: &mut Both, accounts: Vec<AccountMeta>, call: u8, extra: &[&Keypair]) {
    let before = b.get(&STATE);
    let quiet = b.quiet;
    b.quiet = true;
    let result = node::send_lean_traced(b, DECIDER_PROGRAM, &[], accounts, vec![call], extra, |log| {
        assert!(log.iter().any(|l| l.contains("at address 0xdead00000000")), "{log:?}");
    });
    b.quiet = quiet;
    assert!(result.is_err());
    assert_eq!(b.get(&STATE), before);
}

#[test]
fn decider_settles_batch_on_vault_node() {
    let mut b = setup();
    let me = b.payer.pubkey();
    let ns = [0x51; 32];
    let vault = at(&[v::VAULT_SEED, me.as_ref(), &ns]);
    let (committee, pre, post) = ([0x11; 32], [0x22; 32], [0x33; 32]);
    // The circuit is fixed before there is an inbox or a settlement frame.
    let key = sample(&[0; 256]).0.key_id(sha);
    let pin = v::settle_vk_hash_v3(&H, DECIDER_PROGRAM.as_array(), &key, vault.as_array());
    let escape = v::escape_vk_hash_v3(&H, node::ESCAPE_PROGRAM.as_array(), &[0xE1; 32], vault.as_array());
    let init = v::encode_init_vault_v3(
        &ns, DECIDER_PROGRAM.as_array(), node::TRAMPOLINE_PROGRAM.as_array(),
        &pin, &escape, &committee, &[0xEE; 32], &pre, 50, 100, 300, 0, 0,
    );
    let accounts = v::init_vault_v3_accounts(me.to_bytes(), vault.to_bytes(), SYSTEM.to_bytes());
    send_lean(&mut b, PROGRAM, &[], metas(&accounts), init.to_vec(), &[]).unwrap();
    b.vault = vault;

    // Consume the first two deposits and leave the third in the inbox.
    let inbox = [0u64, 1, 2].map(|i| at(&[v::INBOX_V3_SEED, vault.as_ref(), &i.to_le_bytes()]));
    for (addr, amount) in inbox.into_iter().zip([5_000_000, 3_000_000, 2_000_000]) {
        let accounts = v::enqueue_sol_v3_accounts(me.to_bytes(), vault.to_bytes(), addr.to_bytes(), SYSTEM.to_bytes());
        let data = v::encode_enqueue_v3(&[0; 32], amount, me.as_array(), &[0xAA; 32], v::INBOX_KIND_DEPOSIT, 0, b"");
        send_lean(&mut b, PROGRAM, &[], metas(&accounts), data, &[]).unwrap();
    }
    let chain = v::InboxRecordV3::from_account_bytes(&b.get(&inbox[1]).data).unwrap().0.chain;
    let bob = life::who(1);
    let exits = [
        v::ExitV3 { mint: [0; 32], amount: 1_000_000, decimals: 0, recipient: bob.to_bytes(), call_hash: [0; 32] },
        v::ExitV3 { mint: [0; 32], amount: 500_000, decimals: 0, recipient: v::SETTLER_SENTINEL_V3, call_hash: [0; 32] },
    ];
    let stmt = v::SettleStatementV3 {
        instance_id: vault.to_bytes(), pre_root: pre, post_root: post,
        next_committee_or_enc_update: [0; 32],
        exits_merkle_root: v::exit_v3_root(&H, vault.as_array(), &exits),
        exits_count: 2, exits_sol_total: 1_500_000, proved_committee_root: committee,
        consumed_inbox_chain: chain, consumed_to: 2, l1_ref_slot: 100,
    };
    let digest = upload(&mut b, &stmt.to_bytes());
    crank(&mut b, 3);
    // Let another payer finish and settle. Only the opener named by the
    // receipt should get the sentinel exit and the outbox rent.
    b.payer = Keypair::new();
    let submitter = b.payer.pubkey();
    b.put(submitter, SYSTEM, 10_000_000, vec![]);
    let outbox = at(&[v::OUTBOX_V3_SEED, vault.as_ref(), &0u64.to_le_bytes()]);
    let accounts = v::settle_v3_accounts(
        submitter.to_bytes(), vault.to_bytes(), STATE.to_bytes(), outbox.to_bytes(),
        SYSTEM.to_bytes(), inbox[1].to_bytes(), inbox[2].to_bytes(),
    );
    let settle = |b: &mut Both| send_lean(b, PROGRAM, &[], metas(&accounts), v::encode_settle_plain_v3().to_vec(), &[]);
    assert_eq!(settle(&mut b), Err(Some(307)));
    for status in [4, 5] {
        crank(&mut b, status);
        assert_eq!(settle(&mut b), Err(Some(307)));
    }
    crank(&mut b, 2);
    let expected = stmt.to_verified_receipt(&key, PROOF.as_array(), &digest, me.as_array());
    assert_eq!(b.get(&STATE).data, expected);
    settle(&mut b).unwrap();
    let settled = v::VaultV3::from_bytes(&b.get(&vault).data).unwrap();
    assert_eq!((settled.state_root, settled.batch_seq, settled.consumed_seq, settled.sol_reserve), (post, 1, 2, 8_500_000));
    let batch = v::BatchOutboxV3::from_bytes(&b.get(&outbox).data).unwrap();
    assert_eq!((batch.opener, batch.exits_count, batch.claimed_count), (me.to_bytes(), 2, 0));

    let rent = b.get(&outbox).lamports;
    let opener_before = b.get(&me).lamports;
    let vault_before = b.get(&vault).lamports;
    for (i, recipient) in [bob, me].into_iter().enumerate() {
        let (_, siblings) = v::exit_v3_proof(&H, vault.as_array(), &exits, i);
        let claim = v::encode_claim_exit_v3(0, i as u64, &exits[i], &siblings);
        let accounts = v::claim_exit_sol_v3_accounts(vault.to_bytes(), outbox.to_bytes(), recipient.to_bytes(), me.to_bytes());
        send_lean(&mut b, PROGRAM, &[], metas(&accounts), claim.to_vec(), &[]).unwrap();
        if i == 0 {
            assert_eq!(v::BatchOutboxV3::from_bytes(&b.get(&outbox).data).unwrap().claimed_count, 1);
        }
    }
    assert_eq!(b.get(&bob).lamports, 1_000_000);
    assert_eq!(b.get(&me).lamports - opener_before, 500_000 + rent);
    assert_eq!(vault_before - b.get(&vault).lamports, stmt.exits_sol_total);
    assert_eq!(b.get(&outbox).lamports, 0);
}

#[test]
fn decider_four_cranks_and_close() {
    let mut b = setup();
    upload(&mut b, &[1; 256]);
    crank(&mut b, 3);
    let proof = b.get(&PROOF);
    upload(&mut b, &[2; 256]);
    refused(&mut b, vec![ro(PROOF), rw(STATE)], 3, &[]);
    b.put(PROOF, proof.owner, proof.lamports, proof.data);
    for status in [4, 5, 2] {
        crank(&mut b, status);
    }
    let other = Keypair::new();
    let heir = life::who(7);
    b.put(heir, SYSTEM, 1_000_000, vec![]);
    let close = |who| vec![by(who), rw(STATE), rw(heir)];
    refused(&mut b, close(other.pubkey()), 2, &[&other]);
    let me = b.payer.pubkey();
    send_lean(&mut b, DECIDER_PROGRAM, &[], close(me), vec![2], &[]).unwrap();
    assert_eq!(b.get(&STATE).lamports, 0);
    assert_eq!(b.get(&heir).lamports, 11_000_000);
}

#[test]
fn decider_refuses_invalid_inputs() {
    let mut b = setup();
    upload(&mut b, &[1; 256]);
    let accounts = first(&b);
    let proof = b.get(&PROOF);
    // Representative fields on both layouts. The standalone ssqbdec1
    // suite exercises every field and query stage in the current format.
    for offset in [0, 64, 256, HEADER, HEADER + 48] {
        let mut data = proof.data.clone();
        data[PROOF_PREFIX + offset] ^= 1;
        b.put(PROOF, proof.owner, proof.lamports, data);
        refused(&mut b, accounts.clone(), 1, &[]);
    }
    b.put(PROOF, proof.owner, proof.lamports, proof.data);
    for (owner, len, call) in [(DECIDER_PROGRAM, STATE_LEN - 8, 1), (SYSTEM, STATE_LEN, 1), (DECIDER_PROGRAM, STATE_LEN, 4)] {
        b.put(STATE, owner, 10_000_000, vec![0; len]);
        refused(&mut b, accounts.clone(), call, &[]);
    }
    crank(&mut b, 3);
}
