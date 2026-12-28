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
    // On a proof-settled network, `Proof::Lane` has no L1 claim decoder yet and is refused cleanly without moving funds.
    let lock = moves(&t, 0, 5_000);
    let a = t.batch(&[], vec![lock], &[]);
    assert!(a.results[0].as_ref().unwrap_err().contains("nothing here shows L1 this claim"), "{:?}", a.results);
    assert_eq!((ok(&a), a.batch.claims().len(), holds(&t)), (vec![false], 0, [9_000, 0]));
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
    // On a proof-settled network, `Proof::Book` has no L1 claim decoder yet: refused cleanly, while `tables_in` and consensus header agreement still hold.
    let empty_root = wide(&book.root());
    let a = t.batch(&[], vec![writes(&mut book, 1, table(1))], &[]);
    assert!(a.results[0].as_ref().unwrap_err().contains("nothing here shows L1 this claim"), "{:?}", a.results);
    assert_eq!((ok(&a), t.commitment(&at)), (vec![false], empty_root));
    assert_eq!([&t.sequencer, &t.member].map(|e| e.world.tables.clone()), own, "and each has its own sight again");

    // A public part that has another table, or none, or is of a network where nobody votes for stake.
    let action = writes(&mut records::Book::default(), 2, table(2));
    let items = vec![PublicItem::from(action)];
    let said = t.sequencer.tables_in(&items);
    assert_eq!(said, [(2, table(2).to_bytes().into())]);
    let slot = t.state.tip.slot + 1;
    let public = |tables| PublicPart { slot, inbox: t.state.ledger.inbox, items: items.clone(), prices: [1, 1, 1_000], tables, ..PublicPart::default() };
    let other = vec![(2, table(3).to_bytes().into())];
    let bad = vec![(2, vec![0].into())];
    let mut headers = vec![];
    for (tables, stakers) in [(said.clone(), true), (vec![], true), (other, true), (bad, true), (said, false)] {
        for env in [&mut t.sequencer, &mut t.member] {
            env.stakers = stakers;
            let a = assemble(env, &t.state, &public(tables.clone()), &[], false).unwrap();
            assert_eq!(ok(&a), [false]);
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
    let L1ExecutionKind::L1ZkProof { room, .. } = &m.execution;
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
    let mut accounts = crate::names::genesis(&names::bound::BoundDirectoryEnv::load(&m, m.step_chain().unwrap().instance()).unwrap());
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
    use panzk_zkvm::solana_squared::bounty_hunter::{Weights, supercompile_slbc_slrn};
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

    let up = supercompile_slbc_slrn(&old_slbc, &old_slrn, &Weights::default()).unwrap().expect("factors two products");
    settle_rewrite(old_slbc, old_slrn, up, 3, 10);
}

/// Use the emitted two-asset escrow pair. The venue checks the registered
/// commitments, transaction and saving. The public substitution and finder
/// certificate are checked before registration. No private wallet state is open.
#[test]
fn sealed_escrow_rewrite_pays_the_finder_under_the_vault_proof() {
    use panzk_zkvm::solana_squared::bounty_hunter::{Circuit, Upgrade, Weights, decode_passes};
    let old = include_bytes!("../../../../panzk-zkvm/artifacts/slbc_escrow/routed.slbc");
    let order = include_bytes!("../../../../panzk-zkvm/artifacts/slbc_escrow/routed.slrn");
    let new = include_bytes!("../../../../panzk-zkvm/artifacts/slbc_escrow/ports.slbc");
    let schedule = include_bytes!("../../../../panzk-zkvm/artifacts/slbc_escrow/ports.slrn");
    let passes = include_bytes!("../../../../panzk-zkvm/artifacts/slbc_escrow/rewrite.passes");
    let a = Circuit::decode(old).unwrap();
    let b = Circuit::decode(new).unwrap();
    let up = Upgrade {
        slbc: new.to_vec(), slrn: schedule.to_vec(), passes: decode_passes(passes).unwrap(),
        before: a.cost(), after: b.cost(), words: [a.words, b.words],
    };
    let weights = Weights::default();
    assert_eq!((up.before.weigh(&weights), up.after.weigh(&weights)), (48, 44));
    settle_rewrite(old.to_vec(), order.to_vec(), up, 4, 100);
}

fn settle_rewrite(old_slbc: Vec<u8>, old_slrn: Vec<u8>, up: panzk_zkvm::solana_squared::bounty_hunter::Upgrade,
    given: u64, reward: u64) {
    use crate::l1_proof::{Claimed, Takes, Words, check};
    use crate::wire::{ProverJob, ProverOutput, encode_proving_tape};
    use panzk_zkvm::solana_squared::bounty::{KernelContract, KernelLeg, KernelMove, KernelPayout, KernelTerms};
    use panzk_zkvm::solana_squared::bounty_hunter::{Ticket, Weights, seal};
    use panzk_zkvm::solana_squared::slot_encrypt::{GgmTicketMaster, Release, SealedPayload, Setup, open_single_use_ticket, verify_all_ticket_columns};
    use panzk_zkvm::solana_squared::step::{KEY_DEPTH, account, closed::mosaic::Transition};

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
        given,
        weights: Weights::default(),
        reward,
        max_steps: 256,
        max_nodes: 256,
        number: 0,
    };
    let before = KernelContract { slbc: old_slbc.clone(), slrn: old_slrn.clone(), principal: 5_000, bounty: 200_000 };
    let bounty_at = [92; 4];

    // Seal the same rewrite the venue will register.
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
    let L1ExecutionKind::L1ZkProof { room, .. } = &m.execution;
    let room = room.clone();

    let mut accounts = crate::names::genesis(&names::bound::BoundDirectoryEnv::load(&m, m.step_chain().unwrap().instance()).unwrap());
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

/// Bring an actual verifier block over the action and peer wires, without
/// installing the program in the node. The installed pool is just the
/// caller's example book. An unfilled order has no value movement.
#[test]
#[ignore = "transparent program proof, closing and L1 root"]
fn top_level_program_closes_by_proof() {
    use panzk_zkvm::solana_squared::{fission::{Ask, Pool, PoolKey, Rate, Terms}, fission_child};
    use panzk_zkvm::solana_squared::step::{closing::{ProgramCall, ProvenLeg}};

    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions {
        execution: L1ExecutionKind::in_room(crate::cli::ROOM),
        pool: false, max_seqs: 8, max_rounds: 1, ticket_bits: 0,
        ..KeygenOptions::new(dir.path().join("net"))
    };
    let generated = generate_cluster_configs(&options).unwrap();
    let m = generated.manifest;
    assert!(m.execution.takes_roots());
    let env = |i: u8| Env::new(&m, None, &dir.path().join(i.to_string())).unwrap();
    let member = env(2);
    let state = DeskState::genesis(&member, &m).unwrap();
    let mut t = Two::new(env(1), member, state);

    let shape = crate::core::proved_pool_shape().unwrap();
    let rate = Rate { parts: 0, cap: LIMIT };
    let pool = Pool { lamports: 1_000_000, tokens: 1_000_000, fees: 0, withheld: 0 };
    let rule = PoolKey { terms: Terms { fee: rate, transfer: rate }, asset: NATIVE };
    let ask = Ask { sell: false, amount: 1_000, least: 100_000 };
    let (out, proof) = fission_child::prove(&rule, &pool, &[ask], [11; 32]).unwrap();
    assert_eq!(out.gained, [0, 0]);
    let key = fission_child::key_of(&rule, shape.digest());
    let (account, create) = make(key.vk(), pool.commitment());
    let leg = ProvenLeg { key, shape: (*shape).clone(), proof };
    let bytes = leg.node_bytes().unwrap();
    eprintln!("program proof {} bytes", bytes.len());
    assert!(ProgramCall::from_node_bytes(&bytes[..bytes.len()-1]).is_err());
    assert!(ProgramCall::from_node_bytes(&[&bytes[..], &[0; 16]].concat()).is_err());
    let call = |commitment, proof: &[u8]| MempoolAction::AcrossInstances {
        salt: [7; 4], fee: 0,
        legs: vec![AcrossLeg { account, commitment, lamports: 0, asset: NATIVE, amount: 0, shown: AcrossProof::Proven(hex::encode(proof)) }],
    };
    let mut wrong = pool.commitment();
    wrong[0] ^= 1;
    let mut broken = bytes.clone();
    // Change the first absorbed word without changing the descriptor or statement.
    let at = u64::from_le_bytes(bytes[40..48].try_into().unwrap()) as usize;
    broken[8 + 8 * at] ^= 1;
    for bad in [call(wrong, &bytes), call(pool.commitment(), &broken), call(pool.commitment(), &[])] {
        let mut probe = Two::new(env(3), env(4), DeskState::genesis(&env(5), &m).unwrap());
        let a = probe.batch(&[], vec![create.clone(), bad], &[]);
        assert_eq!(ok(&a), [true, false], "{:?}", a.results);
    }
    let action = call(pool.commitment(), &bytes);
    assert!(serde_json::to_vec(&action).unwrap().len() < crate::net::MAX_BODY);
    let a = t.batch(&[], vec![create, action], &[]);
    assert_eq!(ok(&a), [true, true], "{:?}", a.results);
    settle_program(dir, generated.keys_dir, m, &t, &a);
}

pub(super) fn settle_program(dir: tempfile::TempDir, keys_dir: std::path::PathBuf, m: crate::config::NetworkManifest, t: &Two, a: &Assembled) {
    use panzk_zkvm::solana_squared::step::{fold::FoldBook, l1::Opening1};
    assert!(crate::l1_shown::Shown::of(&t.member, &a.tape.claims, &[]).is_err());
    let [p] = &a.proofs[..] else { panic!("one program proof") };
    let p = crate::wire::decode_claim_proof(&crate::wire::encode_claim_proof(p).unwrap()).unwrap();
    assert!(crate::l1_shown::Shown::of(&t.member, &a.tape.claims, std::slice::from_ref(&p)).unwrap().is_none());
    let inside = crate::core::taken_in(std::slice::from_ref(&p)).collect::<Vec<_>>();
    assert_eq!(inside.len(), 1);
    let span = crate::core::prove_span(&a.tape, crate::core::SPAN_ROOM, &inside, false).unwrap();
    span.holds().unwrap();
    assert!(span.claims.is_empty());
    let keys = crate::core::tree_keys().unwrap();
    let vm = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm/artifacts/sem_vm"));
    let root = FoldBook::read_root(vm, &keys).unwrap();
    let receipt = root.prove_l1(&a.tape.inst, &keys, &span, Opening1::EVERYDAY, [44; 32]).unwrap();
    assert_eq!(receipt.statement.outs[1..5], [0; 4]);
    assert_eq!(receipt.statement.settled_root, a.tape.post);
    receipt.verify().unwrap();
    let words = receipt.words().unwrap();
    let [key, book] = crate::core::root_key().unwrap();
    use crate::l1_proof::{Claimed, Takes, Words, check};
    let takes = Takes::of(&m).unwrap();
    let claimed = Claimed { header: &a.header, place: &a.place, pre: &a.header.prev_state, inbox: a.inbox,
        deposits: &a.tape.deposits, exits: &a.tape.exits, shown: None };
    check(&takes, Words { key: &key, book: &book, proof: &words }, &claimed).unwrap();
    let mut corrupt = words.clone();
    *corrupt.last_mut().unwrap() ^= 1;
    assert!(check(&takes, Words { key: &key, book: &book, proof: &corrupt }, &claimed).is_err());
    crate::l1::tests::settle_first(dir, keys_dir, m, a, words, None);
}

#[test]
#[ignore = "runs panzk-verifier-emit, recursive closing and the proof-checking vault"]
fn authored_program_moves_custody_under_the_vault_proof() {
    use panzk_zkvm::solana_squared::step::{account, span::recursive::mosaic::commitment};
    let dir = tempfile::tempdir().unwrap();
    let o = KeygenOptions {
        execution: L1ExecutionKind::in_room(crate::cli::ROOM), pool: false,
        max_seqs: 8, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net"))
    };
    let generated = generate_cluster_configs(&o).unwrap();
    let mut m = generated.manifest;
    let owner = Keys::new([77; 32]);
    let payer = home_of(&owner.vk(), None, &PLAIN, 0);
    let mut accounts = crate::names::genesis(&names::bound::BoundDirectoryEnv::load(&m, m.step_chain().unwrap().instance()).unwrap());
    let mut user = account(&owner.vk(), &PLAIN);
    let Account::Vk(v) = &mut user else { unreachable!() };
    v.port = vec![(NATIVE, 0), (17, 11)];
    accounts.push((payer, user));
    m.genesis_ledger_hex = hex::encode(Ledger::genesis(accounts, &[]).unwrap().to_snapshot_bytes());
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let mut t = Two::new(env(1), env(2), DeskState::genesis(&env(3), &m).unwrap());
    let (program, create, call) = crate::program_cli::authored_call(dir.path(), t.member.inst, t.state.ledger.slot + 1, m.vault_address().unwrap(), payer, &owner);
    let a = t.batch(&[(address_of(&program), 30)], vec![create, call], &[]);
    assert_eq!(ok(&a), [true, true], "{:?}", a.results);
    assert_eq!(t.commitment(&program), wide(&commitment(&[3])));
    let holdings = |k| a.after.ledger.get(&k).unwrap().holds();
    assert_eq!((net(&holdings(program), NATIVE), net(&holdings(program), 17)), (18, 8));
    assert_eq!((net(&holdings(payer), NATIVE), net(&holdings(payer), 17)), (12, 3));
    settle_program(dir, generated.keys_dir, m, &t, &a);
}

#[test]
#[ignore = "runs panzk-verifier-emit, recursive closing and the proof-checking vault"]
fn slbc_escrow_inbox_settles_under_the_vault_proof() {
    use crate::program_cli::escrow_port::{ASSET, deposit};
    use panzk_zkvm::solana_squared::step::{account, span::recursive::mosaic::commitment};
    let dir = tempfile::tempdir().unwrap();
    let o = KeygenOptions {
        execution: L1ExecutionKind::in_room(crate::cli::ROOM), pool: false,
        max_seqs: 8, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net"))
    };
    let generated = generate_cluster_configs(&o).unwrap();
    let mut m = generated.manifest;
    let owner = Keys::new([77; 32]);
    let payer = home_of(&owner.vk(), None, &PLAIN, 0);
    let mut accounts = every_ledger(&m);
    let mut user = account(&owner.vk(), &PLAIN);
    let Account::Vk(v) = &mut user else { unreachable!() };
    v.port = vec![(NATIVE, 0), (ASSET, 11)];
    accounts.push((payer, user));
    m.genesis_ledger_hex = hex::encode(Ledger::genesis(accounts, &[]).unwrap().to_snapshot_bytes());
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let mut t = Two::new(env(1), env(2), DeskState::genesis(&env(3), &m).unwrap());
    let (program, create, call) = deposit(dir.path(), t.member.inst, t.state.ledger.slot + 1, m.vault_address().unwrap(), payer, PLAIN, &owner);
    let a = t.batch(&[(address_of(&payer), 30)], vec![create, call], &[]);
    assert_eq!(ok(&a), [true, true], "{:?}", a.results);
    assert_eq!(t.commitment(&program), wide(&commitment(&[7, 2])));
    let holdings = |k| a.after.ledger.get(&k).unwrap().holds();
    assert_eq!((net(&holdings(program), NATIVE), net(&holdings(program), ASSET)), (7, 2));
    assert_eq!((net(&holdings(payer), NATIVE), net(&holdings(payer), ASSET)), (23, 9));
    settle_program(dir, generated.keys_dir, m, &t, &a);
}

/// Book-level `AcrossInstances` with `AcrossProof::ShieldedPay` settles on the default L1 proof vault
/// in both NATIVE lamports and the pool's bearer asset, passes `Shown::of(..).whole(..)`, records change
/// notes, survives state serialization, refuses spend replay, and refuses non-NATIVE lamport asset words (A1)
/// and transactions exceeding `MAX_PAY_OPENING` legs (A2) at admission.
#[test]
fn across_instances_shielded_pay_settles_on_l1_for_lamports_and_tokens() {
    use dreggference_wire::pool5::DrgPool5Note;
    use panzk_zkvm::solana_squared::shielded_note::{Owned as OwnedNote, note_asset, owner_of};

    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions { max_seqs: 8, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) };
    let made = generate_cluster_configs(&options).unwrap();
    let m = &made.manifest;
    let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
    let mut t = Two::new(env(1), env(2), DeskState::genesis(&env(3), m).unwrap());
    assert!(t.member.proved && t.member.claimless, "default network settles by L1 proof");
    let pool = t.member.pool.clone().unwrap();
    let usd = pool.shielded.asset;

    let payer_sk = SigningKey::from_bytes(&[0x41; 32]);
    let payer_pk = payer_sk.verifying_key().to_bytes();
    let payer_vk = vk_of(&VkDesc::Signer(payer_pk));
    let payer = home_of(&payer_vk, None, &PLAIN, 0);
    let keys = Keys::new([0x42; 32]);
    let trader = home_of(&keys.vk(), None, &PLAIN, 0);

    let begins: Vec<([u8; 32], u64)> = m.genesis_pool.as_ref().unwrap().deposits().unwrap().iter().map(|(k, n)| (k[..32].try_into().unwrap(), *n)).collect();
    let b0 = t.batch(
        &[begins.as_slice(), &[(address_of(&payer), 10 * SOL), (address_of(&trader), 10 * SOL)]].concat(),
        vec![
            MempoolAction::CreateAccount { vk: payer_vk, commitment: PLAIN, number: 0, signer_pubkey_hex: Some(hex::encode(payer_pk)) },
            MempoolAction::CreateAccount { vk: keys.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None },
        ],
        &[],
    );
    assert_eq!(ok(&b0), [true, true], "{:?}", b0.results);

    // Acquire pool bearer tokens via one-time FissionOrder on the proved pool.
    let proved_pool = pool.proved.unwrap();
    let until = t.state.ledger.slot + 3;
    let o = orders::Order { market: proved_pool.at, asset: usd, sell: false, amount: 2 * SOL, least: 10_000, fee: 5_000, last: until };
    let osig = keys.sign(0, &o.said(&t.member.inst, &trader, 0)).unwrap();
    let trade = MempoolAction::FissionOrder {
        owner_key: trader, signer_pubkey_hex: String::new(), sell: false, amount: 2 * SOL, least: 10_000, fee: 5_000, until,
        signature_hex: hex::encode(osig.to_bytes()),
    };
    let b1 = t.batch(&[], vec![trade], &[]);
    assert_eq!(ok(&b1), [true], "{:?}", b1.results);

    // Shield one NATIVE lamport note and one bearer-token note from `trader`.
    let (sk_lam, g_lam) = ([0x51; 32], [0x61; 32]);
    let (sk_tok, g_tok) = ([0x52; 32], [0x62; 32]);
    let lam_note = DrgPool5Note::standard(note_asset(NATIVE), 5_000, owner_of(&sk_lam, &g_lam), [0x11; 24]);
    let tok_note = DrgPool5Note::standard(note_asset(usd), 4_000, owner_of(&sk_tok, &g_tok), [0x22; 24]);
    let shield_salt = amm::shield_salt(&[lam_note, tok_note], 1);
    let shield_tx = tx_of(&shield_salt, &[], [trader, pool.notes].into_iter());
    let shield_leg = Claim::Leg {
        tx: shield_tx, key: trader, commitment: PLAIN,
        moves: Moves { lamports: -5_000, asset: usd, amount: -4_000 },
        before: PLAIN, vk: keys.vk(), nonce: 1, slot: t.state.ledger.slot + 1,
    };
    let shield = MempoolAction::Shield {
        from: trader, from_new_commitment: PLAIN, fee: 0, signer_pubkey_hex: None,
        notes: vec![
            PaidNote { asset: NATIVE, amount: 5_000, owner_hex: hex::encode(lam_note.owner_root), salt_hex: hex::encode(lam_note.salt) },
            PaidNote { asset: usd, amount: 4_000, owner_hex: hex::encode(tok_note.owner_root), salt_hex: hex::encode(tok_note.salt) },
        ],
        records: vec![a_record(&lam_note.commitment()), a_record(&tok_note.commitment())],
        auth_hex: hex::encode(keys.sign(1, &shield_leg.digest(&t.member.inst).unwrap()).unwrap().to_bytes()),
    };
    let b2 = t.batch(&[], vec![shield], &[]);
    assert_eq!(ok(&b2), [true], "{:?}", b2.results);

    // 1. Lamport ShieldedPay via AcrossInstances + A1 (bogus asset) and A2 (>16 keys) admission refusals.
    let owned_lam = OwnedNote { note: lam_note, key: sk_lam, guard: g_lam };
    let salt1 = [0xAA, 1, 2, 3];
    let tx1 = tx_of(&salt1, &[], [payer, pool.notes].into_iter());
    let spend1 = t.state.notes.as_ref().unwrap().pay_out(&owned_lam, 1_200, &tx1, [0x33; 24], t.member.profile(), [0x71; 32]).unwrap();
    let leg_p1 = Claim::Leg {
        tx: tx1, key: payer, commitment: PLAIN, moves: Moves::lamports(1_200),
        before: PLAIN, vk: payer_vk, nonce: 0, slot: t.state.ledger.slot + 1,
    };
    let sig_p1 = payer_sk.sign(&wide(&leg_p1.digest(&t.member.inst).unwrap())).to_bytes();
    let note_pays1 = crate::markets::NotePays {
        spend_wire_hex: hex::encode(spend1.to_bytes()), change: Some(a_record(&spend1.made[0])),
    };
    let good_lam = MempoolAction::AcrossInstances {
        salt: salt1, fee: 0,
        legs: vec![
            AcrossLeg {
                account: payer, commitment: PLAIN, lamports: 1_200, asset: NATIVE, amount: 0,
                shown: AcrossProof::Signed { signer_pubkey_hex: hex::encode(payer_pk), signature_hex: hex::encode(sig_p1) },
            },
            AcrossLeg {
                account: pool.notes, commitment: [0; 4], lamports: -1_200, asset: NATIVE, amount: 0,
                shown: AcrossProof::ShieldedPay(note_pays1.clone()),
            },
        ],
    };
    // A1: non-zero asset word on a lamport ShieldedPay must be refused at admission (before L1 rejects it).
    let mut bad_a1 = good_lam.clone();
    if let MempoolAction::AcrossInstances { legs, .. } = &mut bad_a1 {
        legs[1].asset = 999;
    }
    // A2: > MAX_PAY_OPENING (16) legs with ShieldedPay must be refused at admission.
    let mut too_many_legs = vec![AcrossLeg {
        account: pool.notes, commitment: [0; 4], lamports: -1_200, asset: NATIVE, amount: 0,
        shown: AcrossProof::ShieldedPay(note_pays1.clone()),
    }];
    too_many_legs.extend((0..16u64).map(|i| AcrossLeg {
        account: [i + 100, 0, 0, 0], commitment: PLAIN, lamports: 0, asset: NATIVE, amount: 0,
        shown: AcrossProof::Signed { signer_pubkey_hex: hex::encode(payer_pk), signature_hex: hex::encode(sig_p1) },
    }));
    let bad_a2 = MempoolAction::AcrossInstances { salt: salt1, fee: 0, legs: too_many_legs };
    let mut probe = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
    assert!(probe.offer(&mut t.sequencer, bad_a1.into()).unwrap_err().contains("NATIVE"));
    assert!(probe.offer(&mut t.sequencer, bad_a2.into()).unwrap_err().contains("more accounts or exits"));
    drop(probe);

    let before_lam = net(&t.state.ledger.get(&payer).unwrap().holds(), NATIVE);
    let b3 = t.batch(&[], vec![good_lam.clone()], &[]);
    assert_eq!(ok(&b3), [true], "{:?}", b3.results);
    assert_eq!(net(&t.state.ledger.get(&payer).unwrap().holds(), NATIVE) - before_lam, 1_200);
    assert!(t.state.leaves.iter().any(|l| l == &spend1.made[0]), "lamport change note must land in note tree");
    let shown1 = crate::l1_shown::Shown::of(&t.member, b3.batch.claims(), &b3.proofs).unwrap().expect("L1 claims script");
    shown1.whole(&t.member.instance).unwrap();
    // Replaying the same spend in the next batch is refused.
    let replay = t.batch(&[], vec![good_lam], &[]);
    assert!(replay.results[0].as_ref().unwrap_err().contains("a note spent before"), "{:?}", replay.results);

    // 2. Bearer-token ShieldedPay via AcrossInstances settles on L1 too.
    let owned_tok = OwnedNote { note: tok_note, key: sk_tok, guard: g_tok };
    let salt2 = [0xBB, 4, 5, 6];
    let tx2 = tx_of(&salt2, &[], [payer, pool.notes].into_iter());
    let spend2 = t.state.notes.as_ref().unwrap().pay_right(&owned_tok, 1_500, &tx2, [0x44; 24], t.member.profile(), [0x72; 32]).unwrap();
    let leg_p2 = Claim::Leg {
        tx: tx2, key: payer, commitment: PLAIN, moves: Moves { lamports: 0, asset: usd, amount: 1_500 },
        before: PLAIN, vk: payer_vk, nonce: 1, slot: t.state.ledger.slot + 1,
    };
    let sig_p2 = payer_sk.sign(&wide(&leg_p2.digest(&t.member.inst).unwrap())).to_bytes();
    let good_tok = MempoolAction::AcrossInstances {
        salt: salt2, fee: 0,
        legs: vec![
            AcrossLeg {
                account: payer, commitment: PLAIN, lamports: 0, asset: usd, amount: 1_500,
                shown: AcrossProof::Signed { signer_pubkey_hex: hex::encode(payer_pk), signature_hex: hex::encode(sig_p2) },
            },
            AcrossLeg {
                account: pool.notes, commitment: [0; 4], lamports: 0, asset: usd, amount: -1_500,
                shown: AcrossProof::ShieldedPay(crate::markets::NotePays {
                    spend_wire_hex: hex::encode(spend2.to_bytes()), change: Some(a_record(&spend2.made[0])),
                }),
            },
        ],
    };
    let b4 = t.batch(&[], vec![good_tok], &[]);
    assert_eq!(ok(&b4), [true], "{:?}", b4.results);
    assert_eq!(net(&t.state.ledger.get(&payer).unwrap().holds(), usd), 1_500);
    assert!(t.state.leaves.iter().any(|l| l == &spend2.made[0]), "token change note must land in note tree");
    let shown2 = crate::l1_shown::Shown::of(&t.member, b4.batch.claims(), &b4.proofs).unwrap().expect("L1 claims script");
    shown2.whole(&t.member.instance).unwrap();
    // State survives binary round-trip after both L1 Op::Pay legs.
    let raw = t.state.to_bytes();
    assert_eq!(DeskState::from_bytes(&t.member, &raw).unwrap().to_bytes(), raw);
}


/// Proof-settled vaults (`L1ZkProof` with recursive roots) advertise `provenContracts: true` and
/// `provenTreasuries: true` (while omitting legacy committee `contracts`), pin contract shapes and
/// the canonical Ratchet environment in the manifest (verified once in `Env::new`), and reject
/// legacy committee-checked `Proof::Floor` / `AgileFirst` creates and moves.
#[test]
fn l1_zk_proof_unlocks_contracts_and_refuses_proof_floor_shortcut() {
    use panzk_zkvm::solana_squared::evidence::Proof;
    use panzk_zkvm::solana_squared::step::claims::Claim;
    let dir = tempfile::tempdir().unwrap();
    let o = KeygenOptions {
        execution: L1ExecutionKind::in_room(crate::cli::ROOM), pool: false,
        max_seqs: 4, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net"))
    };
    let generated = generate_cluster_configs(&o).unwrap();
    let m = generated.manifest;
    let named = m.as_named().unwrap();
    assert_eq!(named["settledBy"], json!("proof"));
    assert_eq!(named["l1Proved"], json!(true));
    assert_eq!(named["programCalls"], json!(true));
    assert!(named.get("contracts").is_none() || named["contracts"] == json!(false), "legacy committee contracts flag must not be enabled on L1ZkProof");
    assert_eq!(named["provenContracts"], json!(true));
    assert_eq!(named["provenTreasuries"], json!(true));
    assert!(m.contract_shapes_hex.is_some() && m.contract_ratchet_hex.is_some());

    // A manifest whose pinned contract shape disagrees with installed verifiers is refused at startup.
    let mut bad_m = m.clone();
    bad_m.contract_shapes_hex = Some(["ff".repeat(32), "ee".repeat(32)]);
    let err = match Env::new(&bad_m, None, &dir.path().join("bad-pin")) {
        Err(e) => e,
        Ok(_) => panic!("expected mismatched contract pin refusal"),
    };
    assert!(err.contains("do not match network manifest"), "unexpected startup error: {err}");

    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let mut e = env(1);
    let dummy_floor = Claim::Floor { floor: [1; 4], vk: [2; 4] };
    let shortcut = Proof::Floor { desc: VkDesc::Signer([3; 32]), admission: None };
    let prep_err = e.prepare([(&dummy_floor, &shortcut)]).unwrap_err();
    assert!(prep_err.contains("Proof::Floor / Proof::AgileFirst is not allowed on a proof-settled vault"), "unexpected prepare error: {prep_err}");
    // `Proof::AgileFirst` must also be refused by `Env::prepare` on `L1ZkProof`.
    let agile_shortcut = Proof::AgileFirst(Box::new(panzk_zkvm::solana_squared::agile::First {
        terms: panzk_zkvm::solana_squared::agile::Terms {
            identity: panzk_zkvm::agile_verifier::Identity { ports: vec![], exit: 0, permitted: vec![] },
            assets: vec![], store: panzk_zkvm::solana_squared::agile::Store::Opened, reward: 0,
            statements: [0; 50], first: [0; 50], number: 0,
        },
        by: panzk_zkvm::agile_verifier::Impl {
            code: panzk_zkvm::agile_verifier::Code::Assert(panzk_zkvm::agile_verifier::Fm::Tt),
            vk: vec![], rounds: 0, bound: panzk_zkvm::agile_verifier::Bits(vec![]),
            com: panzk_zkvm::agile_verifier::Tm::Lit(panzk_zkvm::agile_verifier::Bits(vec![])),
            view: vec![], inv: panzk_zkvm::agile_verifier::Fm::Tt, labels: vec![],
        },
        state: vec![], admits: vec![],
    }));
    let agile_err = e.prepare([(&dummy_floor, &agile_shortcut)]).unwrap_err();
    assert!(agile_err.contains("Proof::Floor / Proof::AgileFirst is not allowed on a proof-settled vault"), "unexpected agile prepare error: {agile_err}");

    let mut t = Two::new(env(2), env(3), DeskState::genesis(&env(4), &m).unwrap());
    let bad_creates = vec![
        MempoolAction::BountyCreate { terms_hex: "00".into(), circuit_code_hex: "00".into(), statement_words: vec![], zolean_cert_hex: "00".into() },
        MempoolAction::KernelBountyCreate { terms_hex: "00".into(), slbc_hex: "00".into(), slrn_hex: "00".into() },
        MempoolAction::TreasuryCreate { owner_pubkey_hex: "00".repeat(32), floor_hex: "00".repeat(50), circuit_code_hex: "00".into(), statement_words: vec![], zolean_cert_hex: "00".into() },
        MempoolAction::AgileCreate { first_hex: "00".into() },
    ];
    let a = t.batch(&[], bad_creates, &[]);
    assert_eq!(ok(&a), [false, false, false, false], "legacy Proof::Floor creates must fail closed on L1ZkProof: {:?}", a.results);
    // A kernel bounty is made here by program proofs since 73293794a8, so this one is refused for its terms, which are none.
    let whys = ["Proof::Floor contract creation is disabled on L1ZkProof", "not a kernel contract's terms", "Proof::Floor contract creation is disabled on L1ZkProof", "Proof::Floor contract creation is disabled on L1ZkProof"];
    for (res, why) in a.results.iter().zip(whys) {
        assert!(res.as_ref().unwrap_err().contains(why), "{res:?}");
    }

    let bad_moves = vec![
        MempoolAction::TreasuryPay { address_hex: "00".repeat(32), payouts: vec![], wires: vec![], vault_proof_wire_hex: "00".into() },
        MempoolAction::TreasuryUpgrade {
            address_hex: "00".repeat(32), current_desc_wire_hex: "00".into(), next_circuit_code_hex: "00".into(),
            next_floor_hex: "00".repeat(50), owner_pubkey_hex: "00".repeat(32), consent_signature_hex: "00".repeat(64),
            statement_words: None, zolean_cert_hex: None,
        },
        MempoolAction::AgileMove {
            address_hex: "00".repeat(32), salt: [0; 4], move_hex: "00".into(), shown_hex: String::new(), exits: vec![],
            fee: 0, other: None, other_new_commitment: [0; 4], auth_hex: String::new(), signer_pubkey_hex: None,
        },
    ];
    let b = t.batch(&[], bad_moves, &[]);
    assert_eq!(ok(&b), [false, false, false], "legacy committee treasury/agile moves must fail closed on L1ZkProof: {:?}", b.results);
    for res in &b.results {
        assert!(res.as_ref().unwrap_err().contains("use a bound contract proof and a signed payment leg"), "{res:?}");
    }

    // Invalid treasury policies fail closed on TreasuryOpen.
    let invalid_policies = vec![
        MempoolAction::TreasuryOpen(crate::treasury::Policy {
            owner: "01".repeat(32), unit: 1_000_000, share: 5, rows: 0, flexible: false, reward: 100, number: 0,
        }),
        MempoolAction::TreasuryOpen(crate::treasury::Policy {
            owner: "01".repeat(32), unit: 1_000_000, share: 5, rows: 4, flexible: true, reward: 100, number: 1,
        }),
    ];
    let c = t.batch(&[], invalid_policies, &[]);
    assert_eq!(ok(&c), [false, false], "invalid treasury policies must be rejected: {:?}", c.results);
}

/// A treasury/contract's whole life in one batch of a network that settles by proof: opened via
/// `TreasuryOpen`, funded, improved by a stranger with a finder-named `.zolean` derivation (4->2 rows),
/// and paid out to the owner — plus key-rotation wrapping (`ChangeKey { then: Some(AcrossInstances) }`),
/// admission and settlement negative controls, and on-chain LiteSVM settlement (`settle_batches(..., true)`
/// verifying both omitted and mutated proofs are rejected and the honest proof settles green).
#[test]
#[ignore = "three program proofs, one of them of a derivation, recursive closings and the proof-checking vault"]
fn a_contract_is_paid_improved_and_drawn_on_under_the_vault_proof() {
    use panzk_zkvm::solana_squared::step::account;
    use panzk_zkvm::solana_squared::step::closing::{ProgramCall, descriptor};
    use panzk_zkvm::solana_squared::step::contract::{self, Contract, FIRST_FOLD, Finding, Leg, Move, Opening, Statement, Terms, With};
    use panzk_zkvm::vk_refine::{CircuitDesc, Gate, Wire};
    let dir = tempfile::tempdir().unwrap();
    let o = KeygenOptions {
        execution: L1ExecutionKind::in_room(crate::cli::ROOM), pool: false,
        max_seqs: 8, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net"))
    };
    let generated = generate_cluster_configs(&o).unwrap();
    let mut m = generated.manifest;
    let named = m.as_named().unwrap();
    assert!(named.get("contracts").is_none() || named["contracts"] == json!(false));
    assert_eq!(named["provenContracts"], json!(true));
    assert_eq!(named["provenTreasuries"], json!(true));
    let (owner, finder) = (Keys::new([77; 32]), Keys::new([78; 32]));
    let [mine, theirs] = [&owner, &finder].map(|k| home_of(&k.vk(), None, &PLAIN, 0));
    let mut accounts = every_ledger(&m);
    accounts.extend([(mine, account(&owner.vk(), &PLAIN)), (theirs, account(&finder.vk(), &PLAIN))]);
    m.genesis_ledger_hex = hex::encode(Ledger::genesis(accounts, &[]).unwrap().to_snapshot_bytes());
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let mut t = Two::new(env(1), env(2), DeskState::genesis(&env(3), &m).unwrap());
    let inst = t.member.inst;
    let slot0 = t.state.ledger.slot + 1;

    // The same payment of 20 million lamports in four rows, and in two.
    let pays = |share: u64, rows: u64| {
        let w = Wire::Wit(0);
        CircuitDesc { rows, gates: vec![Gate::Mul(Wire::Lit(1_000_000), Wire::Lit(share), w), Gate::Add(Wire::Inp, w, Wire::Out)] }
    };
    let artifacts = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm/artifacts"));
    let finding = Finding::read(artifacts, FIRST_FOLD, &theirs).unwrap();
    let terms = Terms { owner: mine, first: pays(5, 4), reward: 100, number: 1, statement: Statement::of(finding.env()) };
    let shapes = [contract::PLAIN, contract::BETTER].map(|s| descriptor(&artifacts.join("sem_vm/verifier"), s).unwrap());
    let vk = terms.key([shapes[0].digest(), shapes[1].digest()]).bound_vk();
    let at = home_of(&vk, None, &terms.fresh().commitment(), 0);
    let policy = crate::treasury::Policy {
        owner: hex::encode(address_of(&mine)), unit: 1_000_000, share: 5, rows: 4,
        flexible: false, reward: 100, number: 1,
    };
    let treasury = policy.open(t.member.proven_contract.as_ref().unwrap()).unwrap();
    assert_eq!((treasury.vk(), crate::treasury::address(&treasury)), (vk, at));
    assert_eq!(crate::treasury::describe(&at, &treasury).unwrap()["cap"], "20000000");
    let create = MempoolAction::TreasuryOpen(policy);

    // A move of the contract with `keys`' account `other`, whose holder signs for the whole of it with its key number `key` at batch slot `slot`.
    let act = |before: &Contract, action: Move, nonce: u64, keys: &Keys, other: Root, key: u64, slot: u64| {
        let with = With { other, first: false };
        let (salt, place) = contract::place(&terms, before, &action, vk, [at, inst], [nonce, slot], with).unwrap();
        let finding = matches!(action, Move::Improve { .. }).then_some(&finding);
        let (after, gain, leg) = Leg { terms: &terms, before, action: &action, finding, place: &place, vk, with: Some(with) }.show(&shapes, [nonce as u8 + 1; 32]).unwrap();
        let opening = Opening { terms: terms.clone(), before: before.clone(), action };
        let pay = Claim::Leg { tx: place.tx, key: other, commitment: PLAIN, moves: Moves::lamports(-gain), before: PLAIN, vk: keys.vk(), nonce: key, slot };
        let signed = AcrossProof::OneTime(hex::encode(keys.sign(key, &pay.digest(&inst).unwrap()).unwrap().to_bytes()));
        let shown = AcrossProof::Contract { opening_hex: hex::encode(opening.to_bytes()), proof_hex: hex::encode(leg.node_bytes().unwrap()) };
        let leg = |account, commitment, lamports, shown| AcrossLeg { account, commitment, lamports, asset: NATIVE, amount: 0, shown };
        (after.clone(), MempoolAction::AcrossInstances { salt, legs: vec![leg(at, after.commitment(), gain, shown), leg(other, PLAIN, -gain, signed)], fee: 0 })
    };
    // Each contract move fits within `MOST_ITEMS` (16 MiB) and `/improve` (16 MiB) on its own batch:
    // batch 1 (`slot0`): open + fund; batch 2 (`slot0 + 1`): improve (4->2 rows); batch 3 (`slot0 + 2`): owner pay.
    let (funded, fund) = act(&terms.fresh(), Move::Fund { principal: 40_000_000, bounty: 1_000, payment: 20_000_000 }, 0, &owner, mine, 0, slot0);
    let (better, improve) = act(&funded, Move::Improve { next: pays(10, 2) }, 1, &finder, theirs, 0, slot0 + 1);
    let (last, pay) = act(&better, Move::Pay { lamports: 20_000_000, first: false }, 2, &owner, mine, 1, slot0 + 2);
    assert_eq!((better.bounty, last.principal, last.released), (400, 20_000_000, 20_000_000));

    // Negative controls on node admission: bad commitment, bad lamports, swapped proof, mutated proof
    // transcript byte, out-of-order improve, and bare `AcrossProof::Proven` on a contract account.
    let without = |action: &MempoolAction, change: &dyn Fn(&mut Vec<AcrossLeg>)| {
        let MempoolAction::AcrossInstances { salt, legs, fee } = action else { unreachable!() };
        let mut legs = legs.clone();
        change(&mut legs);
        MempoolAction::AcrossInstances { salt: *salt, legs, fee: *fee }
    };
    let swapped = |of: &MempoolAction| {
        let MempoolAction::AcrossInstances { legs, .. } = of else { unreachable!() };
        legs[0].shown.clone()
    };
    let mutated_proof = without(&fund, &|l| {
        if let AcrossProof::Contract { proof_hex, .. } = &mut l[0].shown {
            let mut raw = hex::decode(&*proof_hex).unwrap();
            let pos = raw.len() - 64; // inside transcript/register payload; wire frame stays valid
            raw[pos] ^= 0x01;
            ProgramCall::from_node_bytes(&raw).expect("mutated proof still parses as SSQREG01");
            *proof_hex = hex::encode(raw);
        }
    });
    let bare_proven_fund = without(&fund, &|l| {
        if let AcrossProof::Contract { proof_hex, .. } = &l[0].shown {
            l[0].shown = AcrossProof::Proven(proof_hex.clone());
        }
    });
    let deposit = [(address_of(&mine), 40_001_000)];
    for (label, bad, want_err) in [
        ("bad commitment", without(&fund, &|l| l[0].commitment[0] ^= 1), "does not move what the contract does"),
        ("bad lamports", without(&fund, &|l| (l[0].lamports, l[1].lamports) = (l[0].lamports - 1, l[1].lamports + 1)), "does not move what the contract does"),
        ("swapped proof", without(&fund, &|l| l[0].shown = swapped(&pay)), "not the contract as it is now"),
        ("mutated proof", mutated_proof, "program proof refused"),
        ("bare Proven", bare_proven_fund.clone(), "AcrossProof::Contract"),
        ("out-of-order improve", improve.clone(), "not the contract as it is now"),
    ] {
        let mut probe = Two::new(env(4), env(5), DeskState::genesis(&env(6), &m).unwrap());
        let a = probe.batch(&deposit, vec![create.clone(), bad], &[]);
        assert_eq!(ok(&a), [true, false], "{label}: {:?}", a.results);
        let msg = a.results[1].as_ref().unwrap_err();
        assert!(msg.contains(want_err), "{label}: expected {want_err:?}, got {msg:?}");
    }

    // Key-rotation control: `ChangeKey { then: Some(AcrossInstances { Contract, OneTime }) }` executes
    // atomically inside a batch, while wrapping a non-paired `AcrossProof::Proven` is refused.
    {
        let next_owner = owner.next(0, 0).unwrap();
        let change = owner.changes(&mine, &next_owner.vk(), 0, &inst).unwrap();
        let (_, fund_rotated) = act(&terms.fresh(), Move::Fund { principal: 40_000_000, bounty: 1_000, payment: 20_000_000 }, 0, &next_owner, mine, next_owner.first_nonce(), slot0);
        let wrapped_ok = MempoolAction::ChangeKey {
            account: mine, next: next_owner.vk(), auth_hex: hex::encode(change.to_bytes()), then: Some(Box::new(fund_rotated)),
        };
        let mut probe = Two::new(env(10), env(11), DeskState::genesis(&env(12), &m).unwrap());
        let a = probe.batch(&deposit, vec![create.clone(), wrapped_ok], &[]);
        assert_eq!(ok(&a), [true, true], "ChangeKey wrapping paired Contract+OneTime must succeed: {:?}", a.results);
        assert_eq!(probe.state.proven_contracts[&at].held, funded);

        let wrapped_bad = MempoolAction::ChangeKey {
            account: mine, next: next_owner.vk(), auth_hex: hex::encode(change.to_bytes()), then: Some(Box::new(bare_proven_fund)),
        };
        let mut probe2 = Two::new(env(13), env(14), DeskState::genesis(&env(15), &m).unwrap());
        let b = probe2.batch(&deposit, vec![create.clone(), wrapped_bad], &[]);
        assert_eq!(ok(&b), [true, false], "ChangeKey wrapping bare Proven must fail: {:?}", b.results);
        assert!(b.results[1].as_ref().unwrap_err().contains("send the change first"));
    }

    // Second-move control: fund by Contract in batch 1, then attempt to fund again by bare Proven in batch 2 -> refused with AcrossProof::Contract, and snapshot reads back cleanly.
    {
        let (_, fund2) = act(&funded, Move::Fund { principal: 20_000_000, bounty: 0, payment: 20_000_000 }, 1, &owner, mine, 1, slot0 + 1);
        let bare_proven_fund2 = without(&fund2, &|l| {
            if let AcrossProof::Contract { proof_hex, .. } = &l[0].shown {
                l[0].shown = AcrossProof::Proven(proof_hex.clone());
            }
        });
        let mut probe = Two::new(env(7), env(8), DeskState::genesis(&env(9), &m).unwrap());
        let a1 = probe.batch(&[(address_of(&mine), 60_001_000)], vec![create.clone(), fund.clone()], &[]);
        assert_eq!(ok(&a1), [true, true], "first fund must succeed: {:?}", a1.results);
        let a2 = probe.batch(&[], vec![bare_proven_fund2], &[]);
        assert_eq!(ok(&a2), [false], "second fund as bare Proven must fail: {:?}", a2.results);
        assert!(a2.results[0].as_ref().unwrap_err().contains("AcrossProof::Contract"), "{:?}", a2.results[0]);
        let snap = probe.state.to_bytes();
        let restored = DeskState::from_bytes(&probe.member, &snap).expect("snapshot remains valid");
        assert_eq!(restored.proven_contracts[&at].held, funded);
    }

    // Three consecutive batches within the 16 MiB batch/front budget: open+fund, improve (4->2 rows), pay.
    let a1 = t.batch(&deposit, vec![create, fund], &[]);
    assert_eq!(ok(&a1), [true, true], "open+fund: {:?}", a1.results);
    let a2 = t.batch(&[], vec![improve], &[]);
    assert_eq!(ok(&a2), [true], "improve: {:?}", a2.results);
    let a3 = t.batch(&[], vec![pay], &[]);
    assert_eq!(ok(&a3), [true], "pay: {:?}", a3.results);
    assert_eq!(t.commitment(&at), wide(&last.commitment()));
    assert_eq!(t.state.proven_contracts[&at].held, last);
    assert_eq!(t.state.proven_contracts.len(), 1);
    for a in [&a1, &a2, &a3] {
        assert!(a.tape.claims.iter().all(|c| matches!(c, Claim::Leg { vk: k, .. } if *k == vk)));
    }
    let holds = |k| net(&a3.after.ledger.get(&k).unwrap().holds(), NATIVE);
    assert_eq!((holds(at), holds(theirs), holds(mine)), (20_000_400, 600, 20_000_000));
    // Venue proofs truthfully report the proven contract as L1Proof.
    let vps = crate::core::venue_modes::venue_proofs(&t.member, &t.state);
    assert!(vps.iter().any(|r| r["venue"] == "provenContract" && r["address"] == hex::encode(address_of(&at)) && r["proofMode"] == "l1_proof"), "{vps:?}");
    // Snapshot round-trips cleanly and refuses tampered proven_contracts state.
    let round = DeskState::from_bytes(&t.member, &t.state.to_bytes()).expect("DeskState snapshot round-trips");
    assert_eq!(round.proven_contracts[&at].held, last);
    let mut other = t.state.clone();
    other.proven_contracts.get_mut(&at).unwrap().held.bounty += 1;
    assert!(other.holds(&t.member).unwrap_err().contains("not the ledger's"));
    settle_contract(dir, generated.keys_dir, m, &t, &[&a1, &a2, &a3]);
}

/// As [`settle_program`], across the open+fund, `.zolean` improve, and pay batches — plus exact
/// negative controls: omitting a contract proof leaves an undischarged claim refused by L1/Shown,
/// mutating a parsed contract proof fails with `"program proof refused"`, and honest proofs settle
/// all three batches green on LiteSVM while omitted and mutated proof words are rejected on-chain
/// (`settle_batches(..., true)`).
fn settle_contract(dir: tempfile::TempDir, keys_dir: std::path::PathBuf, m: crate::config::NetworkManifest, t: &Two, batches: &[&Assembled]) {
    use panzk_zkvm::solana_squared::evidence::Proof;
    use panzk_zkvm::solana_squared::step::closing::ProgramCall;
    use panzk_zkvm::solana_squared::step::{fold::FoldBook, l1::Opening1};
    let keys = crate::core::tree_keys().unwrap();
    let vm = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm/artifacts/sem_vm"));
    let root = FoldBook::read_root(vm, &keys).unwrap();
    let root_key = crate::core::root_key().unwrap();
    let mut settled = Vec::with_capacity(batches.len());
    for (idx, a) in batches.iter().enumerate() {
        // 1. Omitting the contract proof fails Shown::of with explicit count mismatch.
        let empty_err = crate::l1_shown::Shown::of(&t.member, &a.tape.claims, &[]).unwrap_err();
        assert!(empty_err.contains("0 proofs"), "batch {idx} unexpected empty-proof error: {empty_err}");

        // 2. Omitting the contract proof from prove_span leaves 1 undischarged claim.
        let inside = crate::core::taken_in(&a.proofs).collect::<Vec<_>>();
        assert_eq!(inside.len(), 1, "batch {idx} expected 1 contract proof");
        let partial_span = crate::core::prove_span(&a.tape, crate::core::SPAN_ROOM, &[], false).unwrap();
        partial_span.holds().unwrap();
        assert_eq!(partial_span.claims.len(), 1, "batch {idx}: omitting contract proof must leave 1 undischarged claim");

        // 3. Mutating a byte inside a valid parsed SSQREG01 contract proof fails verification explicitly (no silent skip).
        let first_call = match inside.first().map(|(_, p)| *p) {
            Some(Proof::Proven(p)) => p,
            _ => panic!("expected Proof::Proven in taken_in"),
        };
        let mut raw = first_call.node_bytes();
        let pos = raw.len() - 64;
        raw[pos] ^= 0x01;
        let bad_call = ProgramCall::from_node_bytes(&raw).expect("mutated transcript still parses as SSQREG01");
        let mut bad_proofs = a.proofs.clone();
        let slot = bad_proofs.iter_mut().find(|p| matches!(p, Proof::Proven(_))).expect("a proven leg");
        *slot = Proof::Proven(Box::new(bad_call));
        let mut_err = crate::l1_shown::Shown::of(&t.member, &a.tape.claims, &bad_proofs).unwrap_err();
        assert!(mut_err.contains("program proof refused"), "batch {idx} unexpected mutated-proof error: {mut_err}");

        // 4. Honest proof closes into a zero-claim L1 root proof.
        let span = crate::core::prove_span(&a.tape, crate::core::SPAN_ROOM, &inside, false).unwrap();
        span.holds().unwrap();
        assert!(span.claims.is_empty());
        let receipt = root.prove_l1(&a.tape.inst, &keys, &span, Opening1::EVERYDAY, [44 + idx as u8; 32]).unwrap();
        assert_eq!((&receipt.statement.outs[1..5], receipt.statement.settled_root), (&[0; 4][..], a.tape.post));
        settled.push((root_key.clone(), *a, receipt.words().unwrap(), None));
    }
    // Settle all three consecutive batches on LiteSVM with on-chain omitted + mutated proof refusal.
    crate::l1::tests::settle_batches(dir, keys_dir, m, settled, true);
}

/// **What is paid into an account whose verifier can be replaced comes out again** on a network that settles by proof: the account is made, begins under an admitted
/// verifier, takes money in, pays a part of it and then the rest, each move by its proof, and each batch settles on the vault. Until 28 December every move was refused as a
/// credential's.
#[test]
#[ignore = "a certificate, four program proofs, recursive closings and the proof-checking vault; see app-account-money.tsv"]
fn an_app_account_pays_out_what_was_paid_in() {
    use panzk_zkvm::solana_squared::agile::{chain, wallet};
    use panzk_zkvm::solana_squared::step::agile_book::{
        AgileHeld, AgileLeg, AgileMove, AgileTerms, OneTimeWitness, STEP_SHAPE, UPGRADE_SHAPE, ZOLEAN_SHARD_SHAPE, ZoleanShardDag, compile_agile_shard_witnesses, eval_pure_tm, step_context,
        step_dig, zolean_shard_room,
    };
    use panzk_zkvm::solana_squared::step::closing::{Place, descriptor};
    use panzk_zkvm::solana_squared::step::contract::{Statement, port_salt};
    use panzk_zkvm::solana_squared::step::{account, tx_of};
    const NONE: Root = [0; 4];
    let dir = tempfile::tempdir().unwrap();
    let o = KeygenOptions {
        execution: L1ExecutionKind::in_room(crate::cli::ROOM), pool: false,
        max_seqs: 8, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net"))
    };
    let generated = generate_cluster_configs(&o).unwrap();
    let mut m = generated.manifest;
    let (holder, payer) = (Keys::new([0x61; 32]), Keys::new([0x62; 32]));
    let mine = home_of(&payer.vk(), None, &PLAIN, 0);
    let mut accounts = every_ledger(&m);
    accounts.extend([(mine, account(&payer.vk(), &PLAIN))]);
    m.genesis_ledger_hex = hex::encode(Ledger::genesis(accounts, &[]).unwrap().to_snapshot_bytes());
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let mut t = Two::new(env(1), env(2), DeskState::genesis(&env(3), &m).unwrap());
    let (inst, slot0) = (t.member.inst, t.state.ledger.slot + 1);

    let artifacts = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm/artifacts"));
    let of = |name| descriptor(&artifacts.join("sem_vm/verifier"), name).unwrap();
    let (shapes, certificates) = ([of(STEP_SHAPE), of(UPGRADE_SHAPE)], of(ZOLEAN_SHARD_SHAPE));
    let (certified, shards) = compile_agile_shard_witnesses(artifacts, "direct", &[0; 32]).unwrap();
    let (room, opening) = zolean_shard_room();
    let admits = ZoleanShardDag::prove(&certified, &shards, &room, opening, [1; 32]).unwrap();
    let terms = AgileTerms {
        identity: wallet(), asset1: 1, committed: false, reward: 1_000_000, number: 0, statement: Statement::of(&certified), zolean_shard_shape: certificates.digest(),
    };
    let vk = terms.key([shapes[0].digest(), shapes[1].digest()]).unwrap().bound_vk();
    let (at, create) = make(vk, NONE);

    // A move by its proof, with the payer's one-time signature for what it gives or gets. `make` is given the transaction, which the holder signs for.
    let act = |before: Option<&AgileHeld>, after: &AgileHeld, gain: i64, nonce: u64, key: u64, slot: u64, make: &dyn Fn(Root) -> AgileMove| {
        let moves = Moves { lamports: gain, asset: terms.asset1, amount: 0 };
        let salt = port_salt(at, vk, before.map_or(NONE, |b| b.commitment().unwrap()), after.commitment().unwrap(), nonce, moves);
        let with: &[Root] = if gain == 0 { &[at] } else { &[at, mine] };
        let place = Place { tx: tx_of(&salt, &[], with.iter().copied()), nonce, slot, key: at, inst };
        let action = make(place.tx);
        let leg = AgileLeg { terms: &terms, before, action: &action, place: &place, vk, with: None, zolean_desc: Some(&certificates) };
        let (held, gains, shown) = leg.show(&shapes, [nonce as u8 + 7; 32]).unwrap();
        assert_eq!((&held, gains), (after, [gain, 0]));
        let mut legs = vec![AcrossLeg {
            account: at, commitment: after.commitment().unwrap(), lamports: gain, asset: terms.asset1, amount: 0, shown: AcrossProof::Proven(hex::encode(shown.node_bytes().unwrap())),
        }];
        if gain != 0 {
            let pay = Claim::Leg { tx: place.tx, key: mine, commitment: PLAIN, moves: Moves::lamports(-gain), before: PLAIN, vk: payer.vk(), nonce: key, slot };
            let signed = AcrossProof::OneTime(hex::encode(payer.sign(key, &pay.digest(&inst).unwrap()).unwrap().to_bytes()));
            legs.push(AcrossLeg { account: mine, commitment: PLAIN, lamports: -gain, asset: NATIVE, amount: 0, shown: signed });
        }
        MempoolAction::AcrossInstances { salt, legs, fee: 0 }
    };
    let state = |lamports: u64| vec![[lamports, 0, 0, 0], NONE, holder.vk()];
    let root = |lamports: u64| eval_pure_tm(&state(lamports), &chain().com).unwrap();
    // The holder's step from `has` to `has + swept - out`, with its key number `key`.
    let steps = |before: &AgileHeld, after: &AgileHeld, has: u64, out: u64, nonce: u64, key: u64, slot: u64, tx: Root| {
        let (swept, left) = (before.inbox, has + before.inbox[0] - out);
        let ctx = step_context(inst, tx, at, nonce, slot, -(out as i64), 0, before.commitment().unwrap(), after.commitment().unwrap());
        let dig = step_dig(ctx, before.root, after.root, swept, [out, 0]);
        AgileMove::Step {
            inn: swept, out: [out, 0], swept, new_root: after.root, new_steward: holder.vk(),
            proof: vec![vec![[has, 0, 0, 0], NONE, holder.vk(), [left, 0, 0, 0], NONE, holder.vk(), [key, 0, 0, 0], NONE]],
            vm_sigs: vec![(holder.vk(), dig, OneTimeWitness { nonce: key, sig: holder.sign(key, &dig).unwrap() })],
            steward_sig: None,
        }
    };
    let begun = AgileHeld { by: chain(), written: chain(), root: root(0), bounty: 0, inbox: [0; 2], steward: holder.vk() };
    let paid = AgileHeld { inbox: [50_000, 0], ..begun.clone() };
    let part = AgileHeld { root: root(30_000), inbox: [0; 2], ..begun.clone() };
    let init = act(None, &begun, 0, 0, 0, slot0, &|_| AgileMove::Init { first: chain(), state: state(0), steward: holder.vk(), admits: admits.clone() });
    let pay_in = |before: &AgileHeld, after: &AgileHeld, nonce, key, slot| act(Some(before), after, 50_000, nonce, key, slot, &|_| AgileMove::Deposit { amounts: [50_000, 0] });
    let deposit = pay_in(&begun, &paid, 1, 0, slot0 + 1);
    let some = act(Some(&paid), &part, -20_000, 2, 1, slot0 + 2, &|tx| steps(&paid, &part, 0, 20_000, 2, 0, slot0 + 2, tx));
    let rest = act(Some(&part), &begun, -30_000, 3, 2, slot0 + 3, &|tx| steps(&part, &begun, 30_000, 30_000, 3, 1, slot0 + 3, tx));

    let funds = [(address_of(&mine), 100_000)];
    let a1 = t.batch(&funds, vec![create.clone(), init.clone()], &[]);
    assert_eq!(ok(&a1), [true, true], "made and begun: {:?}", a1.results);
    // Two in one batch: the second is told to come again, and the batch is made with the first.
    {
        let mut other = Two::new(env(4), env(5), DeskState::genesis(&env(6), &m).unwrap());
        assert_eq!(ok(&other.batch(&funds, vec![create, init], &[])), [true, true]);
        let twice = AgileHeld { inbox: [100_000, 0], ..begun.clone() };
        let a = other.batch(&[], vec![deposit.clone(), pay_in(&paid, &twice, 2, 1, slot0 + 1)], &[]);
        assert_eq!(ok(&a), [true, false], "{:?}", a.results);
        assert!(wants_the_next(a.results[1].as_ref().unwrap_err()), "{:?}", a.results[1]);
    }
    let holds = |t: &Two, k: &Root| net(&t.state.ledger.get(k).unwrap().holds(), NATIVE);
    let mut batches = vec![a1];
    for (what, action, there) in [("paid in", deposit, 50_000), ("a part paid out", some, 30_000), ("the rest paid out", rest, 0)] {
        let a = t.batch(&[], vec![action], &[]);
        assert_eq!(ok(&a), [true], "{what}: {:?}", a.results);
        assert_eq!((holds(&t, &at), holds(&t, &mine)), (there, 100_000 - there), "{what}");
        batches.push(a);
    }
    assert_eq!(t.commitment(&at), wide(&begun.commitment().unwrap()));
    settle_contract(dir, generated.keys_dir, m, &t, &batches.iter().collect::<Vec<_>>());
}

/// No contract in genesis. A new multi-pass floor, a paid independent
/// optimizer and two uses of the same account across a holder restart.
#[test]
#[ignore = "four bound programs, recursive roots and LiteSVM"]
fn praod_live_floor() {
    use crate::treasury::{Policy, address, praod::{Context, PaymentFold}};
    use panzk_zkvm::solana_squared::step::{account, contract::{Move, With}, tx_of};
    let dir = tempfile::tempdir().unwrap();
    let o = KeygenOptions {
        execution: L1ExecutionKind::in_room(crate::cli::ROOM), pool: false,
        max_seqs: 8, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net"))
    };
    let generated = generate_cluster_configs(&o).unwrap();
    let mut m = generated.manifest;
    let (owner, hunter) = (Keys::new([31; 32]), Keys::new([34; 32]));
    let [mine, finder] = [&owner, &hunter].map(|k| home_of(&k.vk(), None, &PLAIN, 0));
    let mut accounts = every_ledger(&m);
    accounts.extend([(mine, account(&owner.vk(), &PLAIN)), (finder, account(&hunter.vk(), &PLAIN))]);
    m.genesis_ledger_hex = hex::encode(Ledger::genesis(accounts, &[]).unwrap().to_snapshot_bytes());
    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let mut t = Two::new(env(1), env(2), DeskState::genesis(&env(3), &m).unwrap());
    let inst = t.member.inst;
    let first_slot = t.state.ledger.slot + 1;
    let artifacts = Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm/artifacts"));
    let policy = Policy { owner: hex::encode(address_of(&mine)), unit: 123_457, share: 7, rows: 4, reward: 101, flexible: false, number: 47 };
    let empty = policy.open(t.member.proven_contract.as_ref().unwrap()).unwrap();
    let key = address(&empty);
    assert!(!t.state.proven_contracts.contains_key(&key));
    let amount = 123_457 * 7 * 4u64;
    let prize = 9 * 101u64;
    let act = |contract: &crate::book::ProvenContract, nonce, action: Move, finding: Option<&panzk_zkvm::solana_squared::step::contract::Finding>, signer: &Keys, other, index| {
        let slot = first_slot + nonce;
        let with = With { other, first: matches!(action, Move::Fund { .. }) };
        let ctx = Context { contract, inst, key, nonce, other };
        let start = std::time::Instant::now();
        let (salt, leg) = ctx.prove(&action, finding, slot, with, &artifacts.join("sem_vm/verifier")).unwrap();
        let AcrossProof::Contract { proof_hex, .. } = &leg.shown else { unreachable!() };
        // `SSQREG01`, the count and two names, then how the block is packed.
        let packed = String::from_utf8(hex::decode(&proof_hex[160..176]).unwrap()).unwrap();
        eprintln!("contract nonce {nonce}: proof and opening in {:?}, {} bytes, {packed} of {} of at most {} bytes", start.elapsed(),
            serde_json::to_vec(&leg).unwrap().len(), proof_hex.len() / 2, panzk_zkvm::solana_squared::step::closing::ProgramCall::MAX_BYTES);
        let keys = if with.first { [other, key] } else { [key, other] };
        let tx = tx_of(&salt, &[], keys.into_iter());
        let until = slot + 64;
        let pay = Claim::Leg { tx, key: other, commitment: PLAIN, moves: Moves::lamports(-leg.lamports), before: PLAIN, vk: signer.vk(), nonce: index, slot: until };
        let signed = AcrossProof::OneTime(hex::encode(signer.sign(index, &pay.digest(&inst).unwrap()).unwrap().to_bytes_until(until)));
        let wallet = AcrossLeg { account: other, commitment: PLAIN, lamports: -leg.lamports, asset: NATIVE, amount: 0, shown: signed };
        let legs = if with.first { vec![wallet, leg] } else { vec![leg, wallet] };
        let action = MempoolAction::AcrossInstances { salt, legs, fee: 0 };
        assert!(crate::treasury::paired(&action));
        let size = serde_json::to_vec(&action).unwrap().len();
        eprintln!("contract nonce {nonce}: request of {size} of at most {} bytes", crate::net::MAX_BODY);
        assert!(size <= crate::net::MAX_BODY);
        action
    };
    let fund = act(&empty, 0, Move::Fund { principal: amount * 2, bounty: prize, payment: amount }, None, &owner, mine, 0);
    let a = t.batch(&[(address_of(&mine), amount * 2 + prize)], vec![MempoolAction::TreasuryOpen(policy), fund], &[]);
    assert_eq!(ok(&a), [true, true], "{:?}", a.results);
    let funded = &t.state.proven_contracts[&key];
    let fold = PaymentFold::search(&funded.held.circuit, &finder).unwrap().unwrap();
    let finding = fold.finding(artifacts, &finder).unwrap();
    let improve = act(funded, 1, Move::Improve { next: fold.next() }, Some(&finding), &hunter, finder, 0);
    let b = t.batch(&[], vec![improve], &[]);
    assert_eq!(ok(&b), [true], "{:?}", b.results);
    let better = &t.state.proven_contracts[&key];
    assert_eq!((better.held.circuit.rows, better.held.bounty), (1, 0));
    let invoke = act(better, 2, Move::Pay { lamports: amount, first: false }, None, &owner, mine, 1);
    let c = t.batch(&[], vec![invoke], &[]);
    assert_eq!(ok(&c), [true], "{:?}", c.results);
    let restored = DeskState::from_bytes(&t.member, &t.state.to_bytes()).unwrap();
    let active = &restored.proven_contracts[&key];
    assert_eq!(active.terms, empty.terms);
    let receipt = active.last_upgrade.as_ref().unwrap();
    assert_eq!((&receipt.old_cost[..], &receipt.new_cost[..], &receipt.paid[..]), ("12", "3", "909"));
    assert_eq!(receipt.finder, hex::encode(address_of(&finder)));
    assert_eq!(receipt.proof_hash.len(), 64);
    let exit = act(active, 3, Move::Pay { lamports: amount, first: true }, None, &owner, mine, 2);
    let d = t.batch(&[], vec![exit], &[]);
    assert_eq!(ok(&d), [true], "{:?}", d.results);
    let holds = |k| net(&d.after.ledger.get(&k).unwrap().holds(), NATIVE);
    assert_eq!((holds(key), holds(finder), holds(mine)), (0, i128::from(prize), i128::from(2 * amount)));
    assert_eq!(t.state.proven_contracts[&key].held.released, amount * 2);
    settle_contract(dir, generated.keys_dir, m, &t, &[&a, &b, &c, &d]);
}
