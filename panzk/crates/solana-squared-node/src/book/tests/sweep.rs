// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::l1::clean::{Kind, Record};
use dsig_solana_wire::bridge_vault::{self as vault, InboxRecordV3, ReturnSweep};
use dsig_solana_wire::keccak::HostKeccak256 as H;
use dsig_solana_wire::ledger_run::{bytes, token_kind};
use panzk_zkvm::solana_squared::return_sweep::Returned;

/// The native recipient pays exactly its change into a note, in the batch
/// taking the entries. An SPL exit is not a second credit to the ledger.
#[test]
fn spend_sweep_change_and_recover_the_tokens_once() {
    let dir = tempfile::tempdir().unwrap();
    let m = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap().manifest;
    let env = |i: u8| Env::new(&m, None, &dir.path().join(i.to_string())).unwrap();
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, &m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let signer = SigningKey::from_bytes(&[0x41; 32]);
    let pk = signer.verifying_key().to_bytes();
    let vk = vk_of(&VkDesc::Signer(pk));
    let from = home_of(&vk, None, &PLAIN, 0);
    let create = MempoolAction::CreateAccount { vk, commitment: PLAIN, number: 0, signer_pubkey_hex: Some(hex::encode(pk)) };
    let starts: Vec<_> = m.genesis_pool.as_ref().unwrap().deposits().unwrap().iter().map(|(k, n)| (k[..32].try_into().unwrap(), *n)).collect();
    assert!(t.batch(&starts, vec![create], &[]).results[0].is_ok());

    let terms = ReturnSweep { out_mint: [3; 32], min_out: 42, stealth_out_recipient: [4; 32], stealth_refund_recipient: address_of(&from), recovery: [6; 32] };
    let call = terms.bind(&[&[7u8;32][..], &[0,2], &[8;32], &[1], &[9;32], &[1], &[0xf2,60]].concat()).unwrap();
    let hash = bytes(&vault::call_digest(&[8; 32], &call));
    let first = t.state.ledger.inbox;
    let mut chain = [11; 32];
    let mut post = |seq, mint, amount, decimals, to| {
        let payload = vault::inbox_payload_hash_v3(&H, &[]);
        let kind = vault::INBOX_KIND_DEPOSIT;
        chain = vault::inbox_chain_link_v3(&H, &chain, seq, 20, &mint, amount, &terms.recovery, &to, kind, decimals, &payload);
        InboxRecordV3 { seq, posted_slot: 20, mint, amount, decimals, l2_recipient: to, kind, refund_to: terms.recovery, payload_hash: payload, chain }.header_to_bytes()
    };
    let records = [post(first, terms.out_mint, 42, 6, terms.stealth_out_recipient), post(first+1, [0; 32], 40, 0, terms.stealth_refund_recipient)].concat();
    let returned = Returned::read(&[8; 32], &hash, 100, &call, first, [11; 32], chain, &records).unwrap();
    let change = returned.change.unwrap();
    let entries = [returned.proceeds, change].map(|r| Record {
        seq: r.seq, posted_slot: r.posted_slot, mint: r.mint, amount: r.amount, refund: r.refund_to,
        recipient: r.l2_recipient, kind: Kind::Deposit, decimals: r.decimals, chain: r.chain, payload: vec![],
    }.wire().to_entry().unwrap());

    let mut user = Trader::new(1);
    let (note, discovery) = amm::pay_to(&user.payee(), NATIVE, change.amount, &[0x31; 32]).unwrap();
    let notes = t.member.pool.as_ref().unwrap().notes;
    let tx = tx_of(&amm::shield_salt(&[note], 0), &[], [from, notes].into_iter());
    let leg = Claim::Leg { tx, key: from, commitment: PLAIN, moves: Moves::lamports(-(change.amount as i64)), before: PLAIN, vk, nonce: 0, slot: t.state.tip.slot + 1 };
    let shield = MempoolAction::Shield {
        from, from_new_commitment: PLAIN,
        notes: vec![PaidNote { asset: NATIVE, amount: change.amount, owner_hex: hex::encode(note.owner_root), salt_hex: hex::encode(note.salt) }],
        records: vec![wired(&discovery)], fee: 0, auth_hex: hex::encode(signer.sign(&wide(&leg.digest(&t.member.inst).unwrap())).to_bytes()),
        signer_pubkey_hex: Some(hex::encode(pk)),
    };
    let in_notes = |t: &Two| net(&t.state.ledger.get(&notes).unwrap().holds(), NATIVE);
    let before = in_notes(&t);
    let made = t.take(entries.into(), vec![shield], &[]);
    assert!(made.results[0].is_ok(), "{:?}", made.results);
    assert_eq!(t.state.ledger.inbox, first + 2);
    assert_eq!(made.exits, [Exit { recipient: terms.recovery, amount: 42, kind: token_kind(6), data: key_of(&terms.out_mint) }]);
    assert_eq!(net(&t.state.ledger.get(&from).unwrap().holds(), NATIVE), 0);
    assert_eq!(in_notes(&t) - before, i128::from(change.amount));
    let mine = user.notes(&t, NATIVE);
    assert_eq!(mine.len(), 1);
    assert_eq!(mine[0].note.amount, 40);
    let spend = user.renew(&t, &mine[0]);
    assert!(t.batch(&[], vec![spend.clone()], &[]).results[0].is_ok());
    assert!(t.batch(&[], vec![spend], &[]).results[0].is_err());
}
