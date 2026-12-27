// SPDX-License-Identifier: AGPL-3.0-or-later
//! Steps across instances as a node takes them: by its action, in a batch that a member makes again.

use panzk_zkvm::solana_squared::atomic::book as records;
use panzk_zkvm::solana_squared::atomic::{BookLeg, LaneKey, LaneLeg, LaneState, Move};
use panzk_zkvm::solana_squared::step::home_of;

use super::*;
use crate::wire::{AcrossLeg, AcrossProof};

const PLAIN: Root = [1, 0, 0, 0];

fn two(dir: &Path) -> Two {
    let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, pool: false, ..KeygenOptions::new(dir.join("net")) }).unwrap();
    let env = |n: u8| Env { stakers: true, ..Env::new(&made.manifest, None, &dir.join(n.to_string())).unwrap() };
    let (sequencer, member) = (env(1), env(2));
    let state = DeskState::genesis(&member, &made.manifest).unwrap();
    Two::new(sequencer, member, state)
}

fn make(vk: Root, commitment: Root) -> (Root, MempoolAction) {
    (home_of(&vk, None, &commitment, 0), MempoolAction::CreateAccount { vk, commitment, number: 0, signer_pubkey_hex: None })
}

fn ok(a: &Assembled) -> Vec<bool> {
    a.results.iter().map(Result::is_ok).collect()
}

/// Alice puts lamports under the key of a step. Nobody takes them out by adding.
#[test]
fn a_party_locks_through_the_node() {
    let dir = tempfile::tempdir().unwrap();
    let mut t = two(dir.path());
    let alice = SigningKey::from_bytes(&[5; 32]);
    let lane = LaneKey { step: [4, 3, 2, 1], party: 0 };
    let locked = LaneState::Locked.commitment(&[]);
    let (from, first) = make(vk_of(&VkDesc::Signer(alice.verifying_key().to_bytes())), PLAIN);
    let (to, second) = make(vk_of(&VkDesc::Lane(lane)), locked);
    assert_eq!(ok(&t.batch(&[], vec![first, second], &[])), [true, true]);
    let moves = |t: &Two, nonce: u64, n: i64| {
        let (salt, slot) = ([nonce, 9, 9, 9], t.state.ledger.slot + 1);
        let tx = tx_of(&salt, &[], [from, to].into_iter());
        let claim = Claim::Leg { tx, key: from, commitment: PLAIN, moves: Moves::lamports(-n), before: PLAIN, vk: vk_of(&VkDesc::Signer(alice.verifying_key().to_bytes())), nonce, slot };
        let signature_hex = hex::encode(alice.sign(&wide(&claim.digest(&t.member.inst).unwrap())).to_bytes());
        let signed = AcrossProof::Signed { signer_pubkey_hex: hex::encode(alice.verifying_key().to_bytes()), signature_hex };
        let fund = LaneLeg { key: lane, before: LaneState::Locked, reached: vec![], agreed: None, action: Move::Fund };
        let leg = |account, commitment, lamports, shown| AcrossLeg { account, commitment, lamports, asset: NATIVE, amount: 0, shown };
        MempoolAction::AcrossInstances { salt, legs: vec![leg(from, PLAIN, -n, signed), leg(to, locked, n, AcrossProof::Lane(hex::encode(fund.to_bytes())))], fee: 0 }
    };
    let holds = |t: &Two| [from, to].map(|k| net(&t.state.ledger.get(&k).unwrap().holds(), NATIVE));
    let a = t.batch(&[(address_of(&from), 9_000)], vec![], &[]);
    assert!(a.batch.claims().is_empty());
    let lock = moves(&t, 0, 5_000);
    let a = t.batch(&[], vec![lock], &[]);
    assert_eq!((ok(&a), a.batch.claims().len(), holds(&t)), (vec![true], 2, [4_000, 5_000]));
    // Her own signature on it, and still not hers to take.
    let back = moves(&t, 1, -5_000);
    assert_eq!((ok(&t.batch(&[], vec![back], &[])), holds(&t)), (vec![false], [4_000, 5_000]));
}

/// Two nodes see L1's stakes at two moments. What the batch says of them is in its public part, so both make one batch, and what is not there neither takes.
#[test]
fn a_table_of_stakes_is_what_the_public_part_says() {
    let dir = tempfile::tempdir().unwrap();
    let mut t = two(dir.path());
    let (at, create) = make(vk_of(&VkDesc::Book), records::empty());
    assert_eq!(at, records::address());
    t.batch(&[], vec![create], &[]);
    let table = |n: u64| Weights { total: 10 + n, of: BTreeMap::from([([n as u8; 32], n)]) };
    let writes = |book: &mut records::Book, epoch: u64, table: Weights| {
        let key = records::table_key(epoch);
        let leg = BookLeg { path: book.path(&key), action: BookMove::Table { epoch, table: table.clone() } };
        assert!(book.write(key, records::table_value(&table).to_vec()));
        let shown = AcrossProof::Book(hex::encode(leg.to_bytes()));
        MempoolAction::AcrossInstances { salt: [epoch, 8, 8, 8], legs: vec![AcrossLeg { account: at, commitment: book.root(), lamports: 0, asset: NATIVE, amount: 0, shown }], fee: 0 }
    };
    // The proposer's sight of L1, and the member's, after somebody was convicted.
    t.sequencer.world.tables = BTreeMap::from([(1, table(1)), (2, table(2))]);
    t.member.world.tables = BTreeMap::from([(1, table(7))]);
    let own = [t.sequencer.world.tables.clone(), t.member.world.tables.clone()];
    let mut book = records::Book::default();
    let a = t.batch(&[], vec![writes(&mut book, 1, table(1))], &[]);
    assert_eq!((ok(&a), t.commitment(&at)), (vec![true], wide(&book.root())));
    assert_eq!([&t.sequencer, &t.member].map(|e| e.world.tables.clone()), own, "and each has its own sight again");

    // A public part that has another table, or none, or is of a network where nobody votes for stake.
    let action = writes(&mut book.clone(), 2, table(2));
    let items = vec![PublicItem::from(action)];
    let said = t.sequencer.tables_in(&items);
    assert_eq!(said, [(2, hex::encode(table(2).to_bytes()))]);
    let slot = t.state.tip.slot + 1;
    let public = |tables| PublicPart { slot, inbox: t.state.ledger.inbox, items: items.clone(), prices: [1, 1, 1_000], tables, ..PublicPart::default() };
    let other = vec![(2, hex::encode(table(3).to_bytes()))];
    let bad = vec![(2, "00".into())];
    let mut headers = vec![];
    for (tables, stakers, taken) in [(said.clone(), true, true), (vec![], true, false), (other, true, false), (bad, true, false), (said, false, false)] {
        for env in [&mut t.sequencer, &mut t.member] {
            env.stakers = stakers;
            let a = assemble(env, &t.state, &public(tables.clone()), &[], false).unwrap();
            assert_eq!(ok(&a), [taken]);
            headers.push(a.header);
        }
    }
    assert!(headers.chunks(2).all(|h| h[0] == h[1]));
}

/// An order of the fixed dealer's, of the asset 7.
pub(super) fn a_dealers() -> mosaic::Transition {
    use panzk_zkvm::solana_squared::scoring_dealer::scoring_dealer_state_commit;
    use mosaic::Transition;
    let q = 1 << 62;
    let mut x = [0; 85];
    x[..4].copy_from_slice(&scoring_dealer_state_commit(10, 2, &[0; 3]));
    x[4..8].copy_from_slice(&scoring_dealer_state_commit(11, 2, &[0; 3]));
    x[8..15].copy_from_slice(&[1, 0, 0, 10_000, 0, 1, 0]);
    x[15..17].copy_from_slice(&[10, 2]);
    x[20..22].copy_from_slice(&[11, 2]);
    x[25..31].copy_from_slice(&[q, 0, 0, 1, 1, 1]);
    for j in [31, 34, 37] { x[j] = q; }
    x[40] = 9999;
    for j in [52, 63, 74] { x[j..j+11].copy_from_slice(&[0, 0, 0, q/4, 3, 0, u64::MAX, 0, 0, 0, 0]); }
    Transition::dealer(7, &x).unwrap()
}

/// A venue on either side of a signed leg. The committee replays the public
/// orders, the prover sees only its tape, and the L1 machine checks the words.
#[test]
fn mosaic_venues_settle_in_one_node_proof() {
    use crate::l1_proof::{Claimed, Takes, Words, check};
    use crate::wire::{ProverJob, ProverOutput, encode_proving_tape};
    use panzk_zkvm::solana_squared::dark_ladder::dark_ladder_book_commit;
    use panzk_zkvm::solana_squared::step::{KEY_DEPTH, account, closed::mosaic::Transition};

    let dir = tempfile::tempdir().unwrap();
    let execution = L1ExecutionKind::in_room(crate::cli::ROOM);
    let options = KeygenOptions { execution, pool: false, max_seqs: 8, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) };
    let generated = generate_cluster_configs(&options).unwrap();
    let mut m = generated.manifest;
    let L1ExecutionKind::L1ZkProof { room, .. } = &m.execution else { unreachable!() };
    let room = room.clone();
    assert_eq!(crate::l1::room_name(&room), mosaic::ROOM);
    let signers = [11, 12, 13].map(|n| SigningKey::from_bytes(&[n; 32]));
    let keys = signers.each_ref().map(|s| vk_of(&VkDesc::Signer(s.verifying_key().to_bytes())));
    let payers = keys.map(|vk| home_of(&vk, None, &PLAIN, 0));
    let holder = Keys::new([22; 32]);
    let wallet = home_of(&holder.vk(), None, &PLAIN, 0);

    let dealer = a_dealers();
    let mut y = [0; 14];
    y[..4].copy_from_slice(&dark_ladder_book_commit(&[10, 20, 30, 40]));
    y[4..].copy_from_slice(&[2, 2, 30, 25, 0, 4, 10, 20, 30, 40]);
    let ladder = Transition::ladder(7, 1, &y).unwrap();
    let margin = Transition::margin(20, [12, 13, 20, 9], [8, 9]).unwrap();
    // A sponsor rotated an already addressed account into the preapproved
    // improvement. Its transaction is bound to this address and the finder.
    let bounty_at = [91; 4];
    let salt = |i: usize| [i as u64, 5, 6, 7];
    let tx = tx_of(&salt(3), &[], [bounty_at, payers[2]].into_iter());
    let mut bounty_bytes = vec![3];
    bounty_bytes.extend([[6; 4], [7; 4], tx].as_flattened().iter().flat_map(|w| w.to_le_bytes()));
    bounty_bytes.extend([5u64, 4, 1, 100, 80, 0, 80].into_iter().flat_map(u64::to_le_bytes));
    let bounty = Transition::from_node_bytes(&bounty_bytes).unwrap();
    let orders = [dealer, ladder, margin, bounty];
    let mut at = orders.each_ref().map(|v| home_of(&v.vk(), None, &v.before(), 0));
    at[3] = bounty_at;
    let mut accounts = crate::names::genesis();
    for (k, vk) in payers.into_iter().zip(keys) { accounts.push((k, account(&vk, &PLAIN))); }
    accounts.push((wallet, account(&holder.vk(), &PLAIN)));
    for (i, v) in orders.iter().enumerate() {
        let mut a = account(&v.vk(), &v.before());
        let Account::Vk(held) = &mut a else { unreachable!() };
        if i == 1 { held.port = vec![(NATIVE, 0), (7, 3)]; }
        if i == 3 { held.nonce = 1 << KEY_DEPTH; }
        accounts.push((at[i], a));
    }
    m.genesis_ledger_hex = hex::encode(Ledger::genesis(accounts, &[]).unwrap().to_snapshot_bytes());
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let mut t = Two::new(env(1), env(2), DeskState::genesis(&env(3), &m).unwrap());
    let deposits = [payers[0], payers[1], wallet, bounty_at].map(|k| (address_of(&k), 80));
    let slot = t.state.ledger.slot + 1;
    let mut actions = Vec::new();
    for (i, v) in orders.iter().enumerate() {
        let moves = v.moves();
        let venue = AcrossLeg {
            account: at[i], commitment: v.after(), lamports: moves.lamports, asset: moves.asset, amount: moves.amount,
            shown: AcrossProof::Mosaic(hex::encode(v.node_bytes().unwrap())),
        };
        let (payer, vk) = if i == 2 { (wallet, holder.vk()) } else { (payers[i.min(2)], keys[i.min(2)]) };
        let order = if i == 0 { [payer, at[i]] } else { [at[i], payer] };
        let tx = tx_of(&salt(i), &[], order.into_iter());
        let moves = Moves { lamports: -moves.lamports, asset: moves.asset, amount: -moves.amount };
        let leg = Claim::Leg { tx, key: payer, commitment: PLAIN, moves, before: PLAIN, vk, nonce: 0, slot };
        let digest = leg.digest(&t.member.inst).unwrap();
        let shown = if i == 2 {
            AcrossProof::OneTime(hex::encode(holder.sign(0, &digest).unwrap().to_bytes()))
        } else {
            let s = &signers[i.min(2)];
            AcrossProof::Signed { signer_pubkey_hex: hex::encode(s.verifying_key().to_bytes()), signature_hex: hex::encode(s.sign(&wide(&digest)).to_bytes()) }
        };
        let paid = AcrossLeg { account: payer, commitment: PLAIN, lamports: moves.lamports, asset: moves.asset, amount: moves.amount, shown };
        let legs = if i == 0 { vec![paid, venue] } else { vec![venue, paid] };
        actions.push(MempoolAction::AcrossInstances { salt: salt(i), legs, fee: 0 });
    }
    let mut bad = actions[2].clone();
    let MempoolAction::AcrossInstances { legs, .. } = &mut bad else { unreachable!() };
    legs[0].commitment[0] ^= 1;
    actions.insert(0, bad);
    let a = t.batch(&deposits, actions, &[]);
    assert_eq!(ok(&a), [false, true, true, true, true], "{:?}", a.results);
    for (k, v) in at.iter().zip(&orders) { assert_eq!(t.commitment(k), wide(&v.after())); }
    let shown = crate::l1_shown::Shown::of(&t.member, &a.tape.claims, &a.proofs).unwrap().unwrap();
    assert_eq!(shown.calls.len(), 3);
    let [key, book] = crate::core::vault_key(&m).unwrap();
    let job = ProverJob::L1TransparentSpan {
        job_id: 1, first_seq: a.header.seq, last_seq: a.header.seq, room_name: room.clone(), tape_wire_hex: hex::encode(encode_proving_tape(&a.tape)),
    };
    let check_job = |job| {
        let out = crate::core::execute_prover_job(&job, m.bin_profile(), 0, false).unwrap();
        let ProverOutput::L1TransparentSpan { proof_words, post_root, .. } = out else { unreachable!() };
        assert_eq!(post_root, a.tape.post);
        let words = Words { key: &key, book: &book, proof: &proof_words };
        let claimed = Claimed { header: &a.header, place: &a.place, pre: &a.header.prev_state, inbox: a.inbox, deposits: &a.tape.deposits, exits: &a.tape.exits, shown: Some(&shown) };
        let takes = Takes::of(&m).unwrap();
        check(&takes, words, &claimed).unwrap();
        assert!(check(&takes, words, &Claimed { shown: None, ..claimed }).is_err());
        let mut reversed = shown.clone();
        reversed.calls.reverse();
        assert!(check(&takes, words, &Claimed { shown: Some(&reversed), ..claimed }).is_err());
        proof_words
    };
    let proof_words = check_job(job);
    check_job(ProverJob::PermissionlessDaFallback {
        job_id: 2, seq: a.header.seq, room_name: room, inst: a.tape.inst, pre_root: a.tape.pre,
        header_bytes_hex: hex::encode(a.header.to_bytes()), cert_wire_hex: String::new(), published_da_hex: hex::encode(&a.data),
        deposits: a.tape.deposits.clone(), exits: a.tape.exits.clone(),
    });
    crate::l1::tests::settle_proved_batch(dir, generated.keys_dir, m, &a, proof_words, shown);
}

/// Real `(SLBC, SLRN)` supercompiler bounty (`c*a + c*b -> c*(a+b)`) sealed in a 3-of-4 GGM ticket
/// envelope, opened after threshold release, checked against finder-swap frontrunning, and settled
/// through the proof-mode `venues` L1 proof room + `l1_proof::check`.
#[test]
fn sealed_kernel_bounty_upgrades_and_settles_by_l1_proof() {
    use crate::l1_proof::{Claimed, Takes, Words, check};
    use crate::wire::{ProverJob, ProverOutput, encode_proving_tape};
    use panzk_zkvm::solana_squared::bounty::{KernelContract, KernelLeg, KernelMove, KernelPayout, KernelTerms};
    use panzk_zkvm::solana_squared::bounty_hunter::{Ticket, Weights, seal, supercompile_slbc_slrn};
    use panzk_zkvm::solana_squared::slot_encrypt::{GgmTicketMaster, Release, SealedPayload, Setup, open_single_use_ticket, verify_all_ticket_columns};
    use panzk_zkvm::solana_squared::step::{KEY_DEPTH, account, closed::mosaic::Transition};

    // `x = c * a + c * b` on words `c, a, b, lo, hi, lo, hi, x`.
    let u = |xs: &[u32]| xs.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<_>>();
    let form = |ts: &[(u32, bool)]| {
        let terms = ts.iter().flat_map(|(w, d)| [&w.to_le_bytes()[..], if *d { &[1, 1] } else { &[0, 0] }].concat());
        [vec![0; 8], u(&[ts.len() as u32]), terms.collect()].concat()
    };
    let bare = |w: u32| form(&[(w, false)]);
    let sum = [form(&[(5, true), (7, true)]), form(&[(3, true), (7, true)]), form(&[(3, true), (5, true), (3, false), (5, false), (7, true), (7, false)])].concat();
    let muls: Vec<u8> = [0, 1, 3, 4, 0, 2, 5, 6].into_iter().flat_map(bare).collect();
    let old_slbc = [b"SLBC".to_vec(), u(&[1, 8, 4, 1, 2, 0, 0]), u(&[0, 1, 2, 7]), sum, muls].concat();
    let old_slrn = [b"SLRN".to_vec(), u(&[1, 3, 0, 0, 1, 1, 2, 2, 3, 5, 3, 4, 0, 5, 5, 6, 1, 12, 7, 0])].concat();

    let sponsor = SigningKey::from_bytes(&[0x41; 32]);
    let owner = SigningKey::from_bytes(&[0x42; 32]);
    let finder_signer = SigningKey::from_bytes(&[0x43; 32]);
    let thief_signer = SigningKey::from_bytes(&[0x44; 32]);
    let finder = finder_signer.verifying_key().to_bytes();
    let thief = thief_signer.verifying_key().to_bytes();
    let finder_vk = vk_of(&VkDesc::Signer(finder));
    let thief_vk = vk_of(&VkDesc::Signer(thief));
    let finder_acc = home_of(&finder_vk, None, &[0; 4], 0);
    let thief_acc = home_of(&thief_vk, None, &[0; 4], 0);

    let terms = KernelTerms {
        owner: owner.verifying_key().to_bytes(),
        sponsor: sponsor.verifying_key().to_bytes(),
        given: 3,
        weights: Weights::default(),
        reward: 10,
        max_steps: 256,
        max_nodes: 256,
        number: 0,
    };
    let before = KernelContract { slbc: old_slbc.clone(), slrn: old_slrn.clone(), principal: 5_000, bounty: 200_000 };
    let bounty_at = [92; 4];

    // Supercompile `c*a + c*b -> c*(a+b)` and seal into a threshold 3-of-4 GGM ticket envelope.
    let up = supercompile_slbc_slrn(&old_slbc, &old_slrn, &terms.weights).unwrap().expect("factors two products");
    let expected_prize = (up.before.weigh(&terms.weights) - up.after.weigh(&terms.weights))
        .saturating_mul(u128::from(terms.reward))
        .min(before.bounty as u128) as u64;
    assert!(expected_prize > 0);
    let setup = Setup::new_single_use([0x55; 32], 4).unwrap();
    let mut masters: Vec<_> = (0..4).map(|i| GgmTicketMaster::from_seed(i, 1, [i as u8 + 1; 32])).collect();
    let trees: Vec<_> = masters.iter().map(|m| m.build_slab_tree(&setup, 0, 8).unwrap()).collect();
    let roots: Vec<_> = trees.iter().map(|tr| tr.root()).collect();
    let cols: Vec<_> = trees.iter().map(|tr| tr.open_column(0).unwrap()).collect();
    let ticket_keys = verify_all_ticket_columns(&setup, 1, 0, 0, 8, &roots, &cols).unwrap();
    let envelope = seal(
        &up,
        (&old_slbc, &old_slrn),
        address_of(&bounty_at),
        finder,
        &terms.weights,
        Ticket { setup: &setup, epoch: 1, slab: 0, index: 0, threshold: 3, keys: &ticket_keys, token: None },
        &[0x77; 32],
    )
    .unwrap();
    let releases: Vec<Release> = masters.iter_mut().take(3).map(|m| m.release_and_puncture(&setup, 0, 0).unwrap().into_release()).collect();
    let (_, opened_bytes) = open_single_use_ticket(&setup, 3, &ticket_keys, &envelope, &releases).unwrap();
    let SealedPayload::ZoleanSupercompilerBounty { submitter_owner, slbc_bytes, slrn_bytes, ratchet_cert_bytes, .. } =
        SealedPayload::from_bytes(&opened_bytes).unwrap()
    else {
        panic!("expected ZoleanSupercompilerBounty payload");
    };
    assert_eq!(submitter_owner, finder);

    let salt = [9, 8, 7, 6];
    // Anti-frontrunning: swapping the finder in the opened payload or diverting payout to a thief must fail.
    let thief_tx = tx_of(&salt, &[], [bounty_at, thief_acc].into_iter());
    let stolen_cert_leg = KernelLeg {
        terms,
        before: before.clone(),
        action: KernelMove::Improve { slbc: slbc_bytes.clone(), slrn: slrn_bytes.clone(), certificate: ratchet_cert_bytes.clone(), finder: thief },
        salt,
        payout: KernelPayout::Here(thief_acc),
        signature: None,
    };
    assert!(Transition::bounty(&stolen_cert_leg, bounty_at, thief_tx).is_err(), "swapped finder must fail certificate binding");
    let diverted_payout_leg = KernelLeg {
        terms,
        before: before.clone(),
        action: KernelMove::Improve { slbc: slbc_bytes.clone(), slrn: slrn_bytes.clone(), certificate: ratchet_cert_bytes.clone(), finder },
        salt,
        payout: KernelPayout::Here(thief_acc),
        signature: None,
    };
    assert!(Transition::bounty(&diverted_payout_leg, bounty_at, thief_tx).is_err(), "diverted payout must fail pays_finder");

    let tx = tx_of(&salt, &[], [bounty_at, finder_acc].into_iter());
    let leg = KernelLeg {
        terms,
        before,
        action: KernelMove::Improve { slbc: slbc_bytes, slrn: slrn_bytes, certificate: ratchet_cert_bytes, finder },
        salt,
        payout: KernelPayout::Here(finder_acc),
        signature: None,
    };
    let bounty = Transition::bounty(&leg, bounty_at, tx).unwrap();
    assert_eq!(bounty.moves().lamports, -(expected_prize as i64));

    let dir = tempfile::tempdir().unwrap();
    let execution = L1ExecutionKind::in_room(crate::cli::ROOM);
    let options = KeygenOptions { execution, pool: false, max_seqs: 8, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) };
    let mut m = generate_cluster_configs(&options).unwrap().manifest;
    let info = m.as_named().unwrap();
    assert_eq!(info["mosaicVenues"], json!(true));
    assert_eq!(info["programLegs"], json!(m.execution.takes_roots()));
    let L1ExecutionKind::L1ZkProof { room, .. } = &m.execution else { unreachable!() };
    let room = room.clone();

    let mut accounts = crate::names::genesis();
    accounts.push((finder_acc, account(&finder_vk, &[0; 4])));
    let mut bounty_account = account(&bounty.vk(), &bounty.before());
    let Account::Vk(held) = &mut bounty_account else { unreachable!() };
    held.nonce = 1 << KEY_DEPTH;
    accounts.push((bounty_at, bounty_account));
    m.genesis_ledger_hex = hex::encode(Ledger::genesis(accounts, &[]).unwrap().to_snapshot_bytes());
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let mut t = Two::new(env(1), env(2), DeskState::genesis(&env(3), &m).unwrap());
    t.batch(&[(address_of(&bounty_at), 205_000)], vec![], &[]);

    let slot = t.state.ledger.slot + 1;
    let venue_leg = AcrossLeg {
        account: bounty_at,
        commitment: bounty.after(),
        lamports: bounty.moves().lamports,
        asset: NATIVE,
        amount: 0,
        shown: AcrossProof::Mosaic(hex::encode(bounty.node_bytes().unwrap())),
    };
    let finder_claim = Claim::Leg {
        tx,
        key: finder_acc,
        commitment: [0; 4],
        moves: Moves::lamports(expected_prize as i64),
        before: [0; 4],
        vk: finder_vk,
        nonce: 0,
        slot,
    };
    let finder_sig = finder_signer.sign(&wide(&finder_claim.digest(&t.member.inst).unwrap())).to_bytes();
    let paid_leg = AcrossLeg {
        account: finder_acc,
        commitment: [0; 4],
        lamports: expected_prize as i64,
        asset: NATIVE,
        amount: 0,
        shown: AcrossProof::Signed { signer_pubkey_hex: hex::encode(finder), signature_hex: hex::encode(finder_sig) },
    };
    let action = MempoolAction::AcrossInstances { salt, legs: vec![venue_leg, paid_leg], fee: 0 };
    let a = t.batch(&[], vec![action], &[]);
    assert_eq!(ok(&a), [true], "{:?}", a.results);
    assert_eq!(t.commitment(&bounty_at), wide(&bounty.after()));
    assert_eq!(net(&t.state.ledger.get(&finder_acc).unwrap().holds(), NATIVE), i128::from(expected_prize));

    let shown = crate::l1_shown::Shown::of(&t.member, &a.tape.claims, &a.proofs).unwrap().unwrap();
    assert_eq!(shown.calls.len(), 1);
    let [key, book] = crate::core::vault_key(&m).unwrap();
    let job = ProverJob::L1TransparentSpan {
        job_id: 1, first_seq: a.header.seq, last_seq: a.header.seq, room_name: room, tape_wire_hex: hex::encode(encode_proving_tape(&a.tape)),
    };
    let out = crate::core::execute_prover_job(&job, m.bin_profile(), 0, false).unwrap();
    let ProverOutput::L1TransparentSpan { proof_words, post_root, .. } = out else { unreachable!() };
    assert_eq!(post_root, a.tape.post);
    let words = Words { key: &key, book: &book, proof: &proof_words };
    let claimed = Claimed { header: &a.header, place: &a.place, pre: &a.header.prev_state, inbox: a.inbox, deposits: &a.tape.deposits, exits: &a.tape.exits, shown: Some(&shown) };
    let takes = Takes::of(&m).unwrap();
    check(&takes, words, &claimed).unwrap();
    assert!(check(&takes, words, &Claimed { shown: None, ..claimed }).is_err());
}
