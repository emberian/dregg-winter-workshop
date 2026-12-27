// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use dsig_solana_wire::bridge_vault::{self as vault, ReturnSweep};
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
    let first = t.state.ledger.inbox;
    let (returned, entries) = invoke(terms, first, 40);
    let change = returned.change.unwrap();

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
    let made = t.take(entries, vec![shield], &[]);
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

/// Start from an already settled exit. Only the prior vault and outbox are
/// laid down here. The node submits the call, then reads the actual accounts.
fn invoke(terms: ReturnSweep, first: u64, change: u8) -> (Returned, Vec<Entry>) {
    use crate::cli::bootstrap_l1_with_verifier;
    use crate::config::L1ExecutionKind;
    use crate::vault_program;
    use dsig_solana_wire::claim_run::TOKEN;
    use panzk_zkvm::solana_squared::batch::ExitTreeV3;
    use solana_address::Address;
    use solana_keypair::Keypair;
    use solana_signer::Signer as _;

    let dir = tempfile::tempdir().unwrap();
    let mut cluster = generate_cluster_configs(&KeygenOptions {
        pool: false, custody: true,
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
        max_rounds: 1, max_seqs: 4, ticket_bits: 0, tickets: 0, relays: Some(0),
        ..KeygenOptions::new(dir.path().join("vault"))
    }).unwrap();
    let p = cluster.manifest.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit) = ([1; 32], [2; 32]);
    let l = bootstrap_l1_with_verifier(&cluster.manifest, vault_program::LEAN, &cluster.keys_dir, Some(vault_program::LEAN)).unwrap();
    let (program, v, trampoline) = (l.program_id, l.vault_address, l.trampoline_program_id.unwrap());
    let sponsor = Keypair::new();
    let payer = sponsor.pubkey().to_bytes();
    let (venue, stock, output, from) = ([0xa1; 32], [0xa2; 32], [0xa4; 32], [8; 32]);
    let code = std::fs::read(vault_program::default_trampoline_path().with_file_name("crossing_counter.so")).unwrap();
    l.rpc.add_program(&venue, &code).unwrap();
    let pda = |id: [u8; 32], seeds: &[&[u8]]| Address::find_program_address(seeds, &id.into()).0.to_bytes();
    let caller = pda(trampoline, &[vault::CALLER_SEED, &v, &from]);
    let till = pda(venue, &[b"till"]);
    let reserve = pda(program, &[vault::RESERVE_V3_SEED, &v, &terms.out_mint]);
    let outbox = pda(program, &[vault::OUTBOX_V3_SEED, &v, &0u64.to_le_bytes()]);
    let before = [11; 32];
    let mut head = vault::VaultV3::from_bytes(&l.account(&v.into()).unwrap().unwrap().data).unwrap();
    head.batch_seq = 1;
    head.inbox_seq = first;
    head.consumed_seq = first;
    head.inbox_chain = before;
    l.rpc.put(&v, &program, head.to_bytes().to_vec()).unwrap();
    l.airdrop(&v, 100).unwrap();
    l.airdrop(&payer, 100_000_000).unwrap();
    for k in [caller, till] { l.airdrop(&k, 2_000_000).unwrap(); }
    let mut mint = vec![0; 82];
    mint[36..44].copy_from_slice(&1_000u64.to_le_bytes());
    (mint[44], mint[45]) = (6, 1);
    l.rpc.put(&terms.out_mint, &TOKEN, mint).unwrap();
    for (k, owner, n) in [(stock, till, 990u64), (output, caller, 7), (reserve, v, 3)] {
        let mut holding = [&terms.out_mint[..], &owner, &n.to_le_bytes(), &[0; 93]].concat();
        holding[108] = 1;
        l.rpc.put(&k, &TOKEN, holding).unwrap();
    }
    let bare = [&venue[..], &[0, 6], &caller, &[1], &output, &[1], &stock, &[1], &till, &[1],
        &TOKEN, &[0], &[0; 32], &[0], &[0xf2, 100 - change]].concat();
    let call = terms.bind(&bare).unwrap();
    let hash = bytes(&vault::call_digest(&from, &call));
    let exits = [vault::ExitV3 { mint: [0; 32], amount: 100, decimals: 0, recipient: caller, call_hash: hash }];
    let tree = ExitTreeV3::new(&v, 0, &exits).unwrap();
    let out = vault::BatchOutboxV3 {
        exits_merkle_root: tree.root(), opener: payer, exits_count: 1, claimed_count: 0, claimed_bitmap: [0; 256],
    };
    l.rpc.put(&outbox, &program, out.to_bytes().to_vec()).unwrap();
    let send = || l.invoke_swept_exit(&tree, 0, &from, &call, &sponsor);
    send().unwrap();
    assert!(send().is_err());
    let h = l.head().unwrap();
    assert_eq!((h.total, h.reserve), (first + 1 + u64::from(change != 0), u64::from(change)));
    let mut records = vec![];
    let entries = (first..h.total).map(|seq| {
        let key = pda(program, &[vault::INBOX_V3_SEED, &v, &seq.to_le_bytes()]);
        records.extend(l.account(&key.into()).unwrap().unwrap().data);
        let (same, record) = l.finalized_custody(Some(seq)).unwrap();
        assert_eq!(same.tip, h.tip);
        record.unwrap().wire().to_entry().unwrap()
    }).collect();
    (Returned::read(&from, &hash, 100, &call, first, before, h.tip, &records).unwrap(), entries)
}

#[test]
fn a_pool_without_tokens_opens_no_house_book() {
    let dir = tempfile::tempdir().unwrap();
    let m = generate_cluster_configs(&KeygenOptions {
        pool_lamports: 1, max_seqs: 1, max_rounds: 1, ticket_bits: 0,
        ..KeygenOptions::new(dir.path().join("empty"))
    }).unwrap().manifest;
    assert_eq!(m.genesis_pool.unwrap().pool_tokens, 0);
    assert!(m.genesis_markets.is_none());
}
