// SPDX-License-Identifier: AGPL-3.0-or-later
//! A network with the vault's room `venues`, which is `keygen`'s own, and private orders in it. Every batch is made by the sequencer, by a member that proves nothing, and once more from its script
//! ([`Two::take`]), and each is settled by its proof: whatever becomes of an order, no batch that is locked may be one that nobody certifies.

use panzk_zkvm::solana_squared::flow_curve::FlowSide;
use panzk_zkvm::solana_squared::step::{account, closed::mosaic::Transition, home_of};

use super::across_tests::a_dealers;
use super::*;
use crate::l1_proof::{Claimed, Takes, Words, check};
use crate::l1_shown::Shown;
use crate::wire::{AcrossLeg, AcrossProof, ProverJob, ProverOutput, encode_proving_tape};

const PLAIN: Root = [1, 0, 0, 0];

/// The trade `v` with the account at its first place, which `payer` signs for.
fn trade(t: &Two, v: &Transition, payer: &SigningKey, first: bool) -> MempoolAction {
    let signer = payer.verifying_key().to_bytes();
    let vk = vk_of(&VkDesc::Signer(signer));
    let (from, venue) = (home_of(&vk, None, &PLAIN, 0), home_of(&v.vk(), None, &v.before(), 0));
    let (salt, m) = ([t.state.seq, 5, 6, 7], v.moves());
    let keys = if first { [from, venue] } else { [venue, from] };
    let moves = Moves { lamports: -m.lamports, asset: m.asset, amount: -m.amount };
    let claim = Claim::Leg { tx: tx_of(&salt, &[], keys.into_iter()), key: from, commitment: PLAIN, moves, before: PLAIN, vk, nonce: 0, slot: t.state.ledger.slot + 1 };
    let signature = payer.sign(&wide(&claim.digest(&t.member.inst).unwrap()));
    let pays = AcrossLeg {
        account: from, commitment: PLAIN, lamports: moves.lamports, asset: moves.asset, amount: moves.amount,
        shown: AcrossProof::Signed { signer_pubkey_hex: hex::encode(signer), signature_hex: hex::encode(signature.to_bytes()) },
    };
    let sells = AcrossLeg {
        account: venue, commitment: v.after(), lamports: m.lamports, asset: m.asset, amount: m.amount, shown: AcrossProof::Mosaic(hex::encode(v.node_bytes().unwrap())),
    };
    MempoolAction::AcrossInstances { salt, legs: if first { vec![pays, sells] } else { vec![sells, pays] }, fee: 0 }
}

/// `a` with its proof for L1, and with what is shown L1 beside it.
fn proved(m: &NetworkManifest, member: &Env, a: Assembled) -> (Assembled, Vec<u64>, Option<Shown>) {
    let L1ExecutionKind::L1ZkProof { room, .. } = &m.execution else { panic!("a vault that checks proofs") };
    let shown = Shown::of(member, &a.tape.claims, &a.proofs).unwrap();
    let job = ProverJob::L1TransparentSpan {
        job_id: 1, first_seq: a.header.seq, last_seq: a.header.seq, room_name: room.clone(), tape_wire_hex: hex::encode(encode_proving_tape(&a.tape)),
    };
    let ProverOutput::L1TransparentSpan { proof_words, .. } = crate::core::execute_prover_job(&job, m.bin_profile(), 0, false).unwrap() else { panic!("another job's proof") };
    let [key, book] = crate::core::vault_key(m).unwrap();
    let claimed = Claimed { header: &a.header, place: &a.place, pre: &a.header.prev_state, inbox: a.inbox, deposits: &a.tape.deposits, exits: &a.tape.exits, shown: shown.as_ref() };
    check(&Takes::of(m).unwrap(), Words { key: &key, book: &book, proof: &proof_words }, &claimed).unwrap();
    (a, proof_words, shown)
}

#[test]
fn private_orders_beside_venue_trades_are_made_again_and_settle() {
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions { max_seqs: 16, max_rounds: 1, ticket_bits: 0, execution: L1ExecutionKind::in_room(crate::cli::ROOM), ..KeygenOptions::new(dir.path().join("net")) };
    let made = generate_cluster_configs(&options).unwrap();
    let mut m = made.manifest;

    // The accounts of two of the vault's own venues, and who trades with each.
    let payers = [11, 12].map(|n| SigningKey::from_bytes(&[n; 32]));
    let venues = [Transition::margin(20, [12, 13, 20, 9], [8, 9]).unwrap(), a_dealers()];
    let mut accounts: Vec<_> = m.genesis_ledger().unwrap().accounts().map(|(&k, a)| (k, a.clone())).collect();
    for (p, v) in payers.iter().zip(&venues) {
        let vk = vk_of(&VkDesc::Signer(p.verifying_key().to_bytes()));
        accounts.push((home_of(&vk, None, &PLAIN, 0), account(&vk, &PLAIN)));
        accounts.push((home_of(&v.vk(), None, &v.before(), 0), account(&v.vk(), &v.before())));
    }
    m.genesis_ledger_hex = hex::encode(Ledger::genesis(accounts, &[panzk_zkvm::solana_squared::note_box::note_box_vk()]).unwrap().to_snapshot_bytes());

    let env = |n: u8| Env::new(&m, None, &dir.path().join(n.to_string())).unwrap();
    let (mut sequencer, member) = (env(1), env(2));
    sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
    let state = DeskState::genesis(&member, &m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let pool = t.member.pool.clone().unwrap();
    assert!(pool.shielded.on_l1() && t.member.venues);
    let worth = |side, tick| pool.ladder.collateral(side, tick).unwrap();
    let ok = |a: &Assembled| a.results.iter().map(Result::is_ok).collect::<Vec<_>>();
    let paid = |r: &Result<Value, String>| r.as_ref().is_ok_and(|r| r["money"].is_string());
    let crosses = |a: &Assembled| a.proofs.iter().filter(|p| matches!(p, Proof::FissionedPool(_))).count();
    let trades = |a: &Assembled| a.proofs.iter().filter(|p| matches!(p, Proof::Mosaic(_))).count();

    // All that the vault has when it is opened, in the order in which it comes (`cli::bootstrap_l1`).
    let mut begins: Vec<([u8; 32], u64)> = m.genesis_pool.as_ref().unwrap().deposits().unwrap().iter().map(|(k, n)| (k[..32].try_into().unwrap(), *n)).collect();
    begins.extend(m.genesis_markets.as_ref().map(|g| g.deposits().unwrap()).into_iter().flatten());
    begins.extend(m.genesis_agent.as_ref().map(|a| a.deposit()).transpose().unwrap());
    let a = t.batch(&begins, vec![], &[]);
    let mut settled = vec![proved(&m, &t.member, a)];
    let mut who: Vec<Trader> = (0..10).map(Trader::new).collect();
    let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
    let funds: Vec<_> = payers.iter().map(|p| (address_of(&home_of(&vk_of(&VkDesc::Signer(p.verifying_key().to_bytes())), None, &PLAIN, 0)), 80)).collect();
    let a = t.batch(&funds, pays, &[]);
    assert_eq!(ok(&a), [true; 10], "{:?}", a.results);
    settled.push(proved(&m, &t.member, a));

    // Orders that clear with a remainder for the pool, one that its owner replaced, one that is refused, and a trade with a venue before and after them all.
    let until = t.state.tip.slot + 3;
    let (buys, sells) = (worth(FlowSide::Buy, 75), worth(FlowSide::Sell, 50));
    let mut orders = vec![
        who[0].offer(&t, false, 456 * buys, 75, until).0,
        who[1].offer(&t, true, sells, 50, until).0,
        who[2].offer(&t, false, worth(FlowSide::Buy, 40), 40, until).0,
        who[2].offer(&t, false, worth(FlowSide::Buy, 41), 41, until + 1).0,
        who[3].offer(&t, false, buys, 75, until).0,
    ];
    let MempoolAction::FlowCurveOrder { flow_admit_hex, .. } = &mut orders[4] else { unreachable!() };
    *flow_admit_hex = None;
    orders.push(trade(&t, &venues[0], &payers[0], false));
    let a = t.batch(&[], orders, &[]);
    assert_eq!((crosses(&a), trades(&a)), (1, 1), "{:?}", a.results);
    assert!([0, 1, 3].iter().all(|&i| paid(&a.results[i])) && !paid(&a.results[2]) && a.results[4].is_err() && a.results[5].is_ok(), "{:?}", a.results);
    settled.push(proved(&m, &t.member, a));

    // Two that do not meet, beside a trade: the script has receipts in their place.
    let until = t.state.tip.slot + 3;
    let orders = vec![
        trade(&t, &venues[1], &payers[1], true),
        who[4].offer(&t, false, worth(FlowSide::Buy, 30), 30, until).0,
        who[5].offer(&t, true, worth(FlowSide::Sell, 90), 90, until).0,
    ];
    let a = t.batch(&[], orders, &[]);
    assert_eq!((crosses(&a), trades(&a)), (0, 1), "{:?}", a.results);
    assert!(a.results.iter().all(Result::is_ok) && !a.results.iter().any(paid), "{:?}", a.results);
    settled.push(proved(&m, &t.member, a));

    // Two that have all they want of each other: the pool is not asked.
    let until = t.state.tip.slot + 3;
    let orders = vec![who[8].offer(&t, false, worth(FlowSide::Buy, 63), 63, until).0, who[9].offer(&t, true, worth(FlowSide::Sell, 63), 63, until).0];
    let a = t.batch(&[], orders, &[]);
    assert_eq!((crosses(&a), trades(&a)), (0, 0), "{:?}", a.results);
    assert!(a.results.iter().all(paid), "{:?}", a.results);
    settled.push(proved(&m, &t.member, a));

    // And once more with a remainder, by itself, in the batch right after.
    let before = t.state.clone();
    let until = t.state.tip.slot + 3;
    let orders = vec![who[6].offer(&t, false, 456 * buys, 75, until).0, who[7].offer(&t, true, sells, 50, until).0];
    let a = t.batch(&[], orders, &[]);
    assert_eq!((crosses(&a), trades(&a)), (1, 0), "{:?}", a.results);
    assert!(a.results.iter().all(paid), "{:?}", a.results);

    // What it costs to make such a batch once more as the others do.
    let after = std::mem::replace(&mut t.state, before);
    let began = std::time::Instant::now();
    assert_eq!(again(&mut t.member, &t.state, &a.script, &a.header).unwrap().to_bytes(), after.to_bytes());
    println!("a batch with a clearing made again in {:?}", began.elapsed());
    settled.push(proved(&m, &t.member, a));

    let key = crate::core::vault_key(&m).unwrap();
    let settled = settled.iter().map(|(a, words, shown)| (a, words.clone(), shown.clone())).collect();
    crate::l1::tests::settle_all(dir, made.keys_dir, m, key, settled);
}
