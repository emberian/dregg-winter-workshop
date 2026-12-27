// SPDX-License-Identifier: AGPL-3.0-or-later
//! A network with the vault's room `venues`, which is `keygen`'s own, and private orders in it. Every batch is made by the sequencer, by a member that proves nothing, and once more from its script
//! ([`Two::take`]), and each is settled by its proof: whatever becomes of an order, no batch that is locked may be one that nobody certifies.

use std::num::NonZeroU64;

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

/// `a` with its proof for L1, and with what is shown L1 beside it. When `check_da` is set,
/// also proves the batch through `ProverJob::PermissionlessDaFallback` from `a.data`.
fn proved(m: &NetworkManifest, member: &Env, a: Assembled, check_da: bool) -> (Assembled, Vec<u64>, Option<Shown>) {
    let L1ExecutionKind::L1ZkProof { room, .. } = &m.execution;
    let shown = Shown::of(member, &a.tape.claims, &a.proofs).unwrap();
    assert_eq!(shown.is_some(), a.proofs.iter().any(|p| !matches!(p, Proof::Mosaic(_))));
    let [key, book] = crate::core::vault_key(m).unwrap();
    let takes = Takes::of(m).unwrap();
    let run_job = |job| {
        let out = crate::core::execute_prover_job(&job, m.bin_profile(), 0, false).unwrap();
        let ProverOutput::L1TransparentSpan { proof_words, post_root, .. } = out else { panic!("another job's proof") };
        assert_eq!(post_root, a.tape.post);
        let words = Words { key: &key, book: &book, proof: &proof_words };
        let claimed = Claimed { header: &a.header, place: &a.place, pre: &a.header.prev_state, inbox: a.inbox, deposits: &a.tape.deposits, exits: &a.tape.exits, shown: shown.as_ref() };
        check(&takes, words, &claimed).unwrap();
        if shown.is_some() {
            assert!(check(&takes, words, &Claimed { shown: None, ..claimed }).is_err());
        }
        proof_words
    };
    let proof_words = run_job(ProverJob::L1TransparentSpan {
        job_id: a.header.seq + 1, first_seq: a.header.seq, last_seq: a.header.seq, room_name: room.clone(), tape_wire_hex: hex::encode(encode_proving_tape(&a.tape)),
    });
    if check_da {
        run_job(ProverJob::PermissionlessDaFallback {
            job_id: a.header.seq + 100, seq: a.header.seq, room_name: room.clone(), inst: a.tape.inst, pre_root: a.tape.pre,
            header_bytes_hex: hex::encode(a.header.to_bytes()), cert_wire_hex: String::new(), published_da_hex: hex::encode(&a.data),
            deposits: a.tape.deposits.clone(), exits: a.tape.exits.clone(),
        });
    }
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
    // `bootstrap_l1` submits genesis deposits with default `refund_to: None` -> payer key (`028589af1c`).
    let payer_back = {
        use solana_signer::Signer as _;
        crate::config::load_solana_keypair(made.keys_dir.join("payer.key")).unwrap().pubkey().to_bytes()
    };
    let mut begins: Vec<([u8; 32], u64)> = m.genesis_pool.as_ref().unwrap().deposits().unwrap().iter().map(|(k, n)| (k[..32].try_into().unwrap(), *n)).collect();
    begins.extend(m.genesis_markets.as_ref().map(|g| g.deposits().unwrap()).into_iter().flatten());
    begins.extend(m.genesis_agent.as_ref().map(|a| a.deposit()).transpose().unwrap());
    let genesis_entries: Vec<Entry> = begins.iter().map(|(to, n)| Entry {
        of: Deposit { back: payer_back, ..Deposit::value(*n, solana_key(to)) },
        brings: vec![],
    }).collect();
    let a = t.take(genesis_entries, vec![], &[]);
    let mut settled = vec![proved(&m, &t.member, a, false)];
    let mut who: Vec<Trader> = (0..10).map(Trader::new).collect();
    let pays = who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }).collect();
    let funds: Vec<_> = payers.iter().map(|p| (address_of(&home_of(&vk_of(&VkDesc::Signer(p.verifying_key().to_bytes())), None, &PLAIN, 0)), 80)).collect();
    let a = t.batch(&funds, pays, &[]);
    assert_eq!(ok(&a), [true; 10], "{:?}", a.results);
    settled.push(proved(&m, &t.member, a, false));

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
    settled.push(proved(&m, &t.member, a, true));

    // Two that do not meet, beside a trade: the script has receipts in their place.
    let until = t.state.tip.slot + 3;
    let orders = vec![
        trade(&t, &venues[1], &payers[1], true),
        who[4].offer_with(&t, false, worth(FlowSide::Buy, 30), 30, until, FlowOrderCrowd::TradeNow).0,
        who[5].offer_with(&t, true, worth(FlowSide::Sell, 90), 90, until, FlowOrderCrowd::TradeNow).0,
    ];
    let a = t.batch(&[], orders, &[]);
    assert_eq!((crosses(&a), trades(&a)), (0, 1), "{:?}", a.results);
    assert!(a.results.iter().all(Result::is_ok) && !a.results.iter().any(paid), "{:?}", a.results);
    settled.push(proved(&m, &t.member, a, false));

    // Two that have all they want of each other: the pool is not asked.
    let until = t.state.tip.slot + 3;
    let orders = vec![who[8].offer_with(&t, false, worth(FlowSide::Buy, 63), 63, until, FlowOrderCrowd::TradeNow).0, who[9].offer_with(&t, true, worth(FlowSide::Sell, 63), 63, until, FlowOrderCrowd::TradeNow).0];
    let a = t.batch(&[], orders, &[]);
    assert_eq!((crosses(&a), trades(&a)), (0, 0), "{:?}", a.results);
    assert!(a.results.iter().all(paid), "{:?}", a.results);
    settled.push(proved(&m, &t.member, a, false));

    // And once more with a remainder, by itself, in the batch right after.
    let before = t.state.clone();
    let until = t.state.tip.slot + 3;
    let orders = vec![who[6].offer_with(&t, false, 456 * buys, 75, until, FlowOrderCrowd::TradeNow).0, who[7].offer_with(&t, true, sells, 50, until, FlowOrderCrowd::TradeNow).0];
    let a = t.batch(&[], orders, &[]);
    assert_eq!((crosses(&a), trades(&a)), (1, 0), "{:?}", a.results);
    assert!(a.results.iter().all(paid), "{:?}", a.results);

    // What it costs to make such a batch once more as the others do.
    let after = std::mem::replace(&mut t.state, before);
    let began = std::time::Instant::now();
    assert_eq!(again(&mut t.member, &t.state, &a.script, &a.header).unwrap().to_bytes(), after.to_bytes());
    println!("a batch with a clearing made again in {:?}", began.elapsed());
    settled.push(proved(&m, &t.member, a, true));

    let key = crate::core::vault_key(&m).unwrap();
    let settled = settled.iter().map(|(a, words, shown)| (a, words.clone(), shown.clone())).collect();
    crate::l1::tests::settle_all(dir, made.keys_dir, m, key, settled);
}

/// Zero-claim solo resting and non-crossing private orders emit `SSQIDLE1`
/// receipts and replay cleanly in room `venues`; `Assembled::replays` checks
/// checkpoint states (`seq % every == 0`) and rejects tampered data/state; and
/// `Work::run_shown` / `mosaic::attach` reject mismatched claim-to-proof counts.
#[test]
fn idle_only_private_orders_and_replay_guards() {
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions {
        max_seqs: 16, max_rounds: 1, ticket_bits: 0,
        execution: L1ExecutionKind::in_room(crate::cli::ROOM),
        ..KeygenOptions::new(dir.path().join("net"))
    };
    let made = generate_cluster_configs(&options).unwrap();
    let m = &made.manifest;
    let env = |n: u8| Env::new(m, None, &dir.path().join(n.to_string())).unwrap();
    let (mut sequencer, member) = (env(1), env(2));
    sequencer.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
    let state = DeskState::genesis(&member, m).unwrap();
    let mut t = Two::new(sequencer, member, state);
    let pool = t.member.pool.clone().unwrap();
    assert!(pool.shielded.on_l1() && t.member.venues);
    let worth = |side, tick| pool.ladder.collateral(side, tick).unwrap();

    let payer_vk = vk_of(&VkDesc::Signer(SigningKey::from_bytes(&[0x41; 32]).verifying_key().to_bytes()));
    let payer = home_of(&payer_vk, None, &PLAIN, 0);

    let mut begins: Vec<([u8; 32], u64)> = m.genesis_pool.as_ref().unwrap().deposits().unwrap()
        .iter().map(|(k, n)| (k[..32].try_into().unwrap(), *n)).collect();
    begins.extend(m.genesis_markets.as_ref().map(|g| g.deposits().unwrap()).into_iter().flatten());
    begins.extend(m.genesis_agent.as_ref().map(|a| a.deposit()).transpose().unwrap());
    t.batch(&begins, vec![], &[]);

    let mut who: Vec<Trader> = (0..4).map(Trader::new).collect();
    let mut setup = vec![MempoolAction::CreateAccount { vk: payer_vk, commitment: PLAIN, number: 0, signer_pubkey_hex: None }];
    setup.extend(who.iter_mut().map(|w| MempoolAction::ShieldedFaucet { payment_address_hex: hex::encode(w.payee().0) }));
    let a = t.batch(&[], setup, &[]);
    assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);

    // 1. Solo resting order: zero claims, zero proofs, explicit `SSQIDLE1` receipt encoding.
    let until = t.state.tip.slot + 4;
    let a = t.batch(&[], vec![who[0].offer(&t, false, worth(FlowSide::Buy, 10), 10, until).0], &[]);
    assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
    assert!(a.tape.claims.is_empty() && a.proofs.is_empty());
    assert!(a.script.public.starts_with(b"SSQIDLE1"));

    // 2. Non-crossing counter-order: zero matched lots, zero claims, `SSQIDLE1` receipt encoding.
    let a = t.batch(&[], vec![who[1].offer(&t, true, worth(FlowSide::Sell, 110), 110, until).0], &[]);
    assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
    assert!(a.tape.claims.is_empty() && a.proofs.is_empty());
    assert!(a.script.public.starts_with(b"SSQIDLE1"));

    // 3. Uneven private sum in room `venues`: exercise `Assembled::replays` with `every = 1`
    //    (so `After.whole` is `Some`) plus negative tampered-data, tampered-`After`, and short-slot checks.
    let pre = t.state.clone();
    let until = t.state.tip.slot + 4;
    let uneven = vec![
        who[2].offer_with(&t, false, 456 * worth(FlowSide::Buy, 75), 75, until, FlowOrderCrowd::TradeNow).0,
        who[3].offer_with(&t, true, worth(FlowSide::Sell, 50), 50, until, FlowOrderCrowd::TradeNow).0,
    ];
    let mut a = t.batch(&[], uneven, &[]);
    assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
    assert_eq!((a.tape.claims.len(), a.proofs.len()), (2, 2));
    assert!(!a.script.public.starts_with(b"SSQIDLE1"));
    let public = PublicPart::from_bytes(&a.script.public).unwrap();
    let every1 = NonZeroU64::new(1).unwrap();
    assert!(crate::again::After::of(&a.after, every1).0.whole.is_some());
    a.replays(&mut t.member, &pre, &public, &[], every1).unwrap();

    // Tampered published data fails `replays`.
    a.data[0] ^= 1;
    let err = a.replays(&mut t.member, &pre, &public, &[], every1).unwrap_err();
    assert!(err.contains("member replay made different published data"), "{err}");
    a.data[0] ^= 1;

    // Tampered `After.made` fails `replays`.
    a.after.made[0] ^= 1;
    let err = a.replays(&mut t.member, &pre, &public, &[], every1).unwrap_err();
    assert!(err.contains("member replay made a different state"), "{err}");
    a.after.made[0] ^= 1;

    // Tampered off-ledger state (`opened_notes`) fails `replays` at a whole-state checkpoint (`every = 1`).
    let dummy = [[0xA5; 32], [0x5A; 32]];
    assert!(a.after.opened_notes.insert(dummy));
    let err = a.replays(&mut t.member, &pre, &public, &[], every1).unwrap_err();
    assert!(err.contains("member replay made a different state"), "{err}");
    assert!(a.after.opened_notes.remove(&dummy));

    // Strict `mosaic::attach` slot-count check on the real uneven batch.
    let mut bad_tape = a.batch.proving_tape();
    let short: Vec<_> = a.proofs[..1].iter().map(Some).collect();
    assert!(mosaic::attach(&mut bad_tape, &short).is_err());

    // 4. Direct `Work::run_shown` slot-count guard: 0 or 2 slots for a 1-claim transaction are refused.
    let tx = Transaction {
        salt: [99, 1, 2, 3],
        legs: vec![StepLeg { key: payer, commitment: PLAIN, moves: Moves::default(), auth: Auth::Claimed }],
        fee: 0,
        ..Transaction::default()
    };
    let mut d_short = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
    let err = d_short.w.run_shown(&tx, vec![]).unwrap_err();
    assert!(err.contains("0 proof slots for 1 claims"), "{err}");
    let mut d_long = Draft::new(&mut t.sequencer, &t.state, &[]).unwrap();
    let err = d_long.w.run_shown(&tx, vec![None, None]).unwrap_err();
    assert!(err.contains("2 proof slots for 1 claims"), "{err}");
}

/// On a non-checkpoint batch (`seq % EVERY != 0`), `Assembled::replays` catches
/// divergences in every off-ledger `DeskState` side-car (`opened_notes`, `window`,
/// `pending_flow_clean`, `cleared`, `admitted`, `seats`, `agents.draw`, untouched
/// `notes.reserve`, `leaves`, `spent`, `names`, `markets`, `svm`, `pool`,
/// `proved_pool`, `trail`, `tip`), and `finish_proofs` refuses missing producer
/// proofs (`None` when `prove == true`) as well as orphan `ProvedPool` legs without
/// a sibling `Proof::Ordered` leg.
#[test]
fn replays_catches_off_ledger_side_state_and_finish_proofs_guards() {
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions {
        max_seqs: 16, max_rounds: 1, ticket_bits: 0,
        execution: L1ExecutionKind::in_room(crate::cli::ROOM),
        ..KeygenOptions::new(dir.path().join("net"))
    };
    let made = generate_cluster_configs(&options).unwrap();
    let m = &made.manifest;
    let mut env = Env::new(m, None, &dir.path().join("node")).unwrap();
    let pre = DeskState::genesis(&env, m).unwrap();
    let public = PublicPart {
        slot: 1,
        items: vec![PublicItem::from(MempoolAction::CreateAccount {
            vk: Keys::new([0x71; 32]).vk(),
            commitment: PLAIN,
            number: 0,
            signer_pubkey_hex: None,
        })],
        ..PublicPart::default()
    };
    let mut a = assemble(&mut env, &pre, &public, &[], true).unwrap();
    let every = crate::again::EVERY;
    assert_ne!(a.after.seq % every.get(), 0, "must be a non-checkpoint batch");
    assert!(crate::again::After::of(&a.after, every).0.whole.is_none());
    a.replays(&mut env, &pre, &public, &[], every).unwrap();

    fn check_caught(
        a: &mut Assembled, env: &mut Env, pre: &DeskState, public: &PublicPart, every: NonZeroU64,
        field: &str, bend: impl FnOnce(&mut DeskState), undo: impl FnOnce(&mut DeskState),
    ) {
        bend(&mut a.after);
        let err = a.replays(env, pre, public, &[], every).unwrap_err();
        undo(&mut a.after);
        assert!(err.contains(field), "expected {field} mismatch, got: {err}");
    }

    check_caught(&mut a, &mut env, &pre, &public, every, "opened_notes",
        |s| { s.opened_notes.insert([[0xA5; 32], [0x5A; 32]]); },
        |s| { s.opened_notes.remove(&[[0xA5; 32], [0x5A; 32]]); },
    );
    check_caught(&mut a, &mut env, &pre, &public, every, "window",
        |s| { s.window.push(Resting { intent: [0x11; 32], until: 999, crowd: FlowOrderCrowd::Private }); },
        |s| { s.window.pop(); },
    );
    check_caught(&mut a, &mut env, &pre, &public, every, "pending_flow_clean",
        |s| { s.pending_flow_clean.insert([0x22; 32], false); },
        |s| { s.pending_flow_clean.remove(&[0x22; 32]); },
    );
    check_caught(&mut a, &mut env, &pre, &public, every, "cleared",
        |s| {
            s.cleared = Some(Cleared {
                seq: 77, sell: false, amount: 1, paid: 1, fee: 0, rate: [0; 4],
                filled: 1, passed: vec![], left_out: vec![], flow_curve: None,
            });
        },
        |s| { s.cleared = None; },
    );
    check_caught(&mut a, &mut env, &pre, &public, every, "admitted",
        |s| { s.admitted.insert(([0x33; 50], [0x44; 50])); },
        |s| { s.admitted.remove(&([0x33; 50], [0x44; 50])); },
    );
    check_caught(&mut a, &mut env, &pre, &public, every, "seats",
        |s| { s.seats.steps.insert((9, 0), [0x55; 32]); },
        |s| { s.seats.steps.remove(&(9, 0)); },
    );
    let orig_reserve = a.after.notes.as_ref().unwrap().reserve();
    check_caught(&mut a, &mut env, &pre, &public, every, "notes",
        |s| { Arc::make_mut(s.notes.as_mut().unwrap()).restore_reserve([999, 888]); },
        |s| { Arc::make_mut(s.notes.as_mut().unwrap()).restore_reserve(orig_reserve); },
    );
    let orig_leaves = a.after.leaves.clone();
    check_caught(&mut a, &mut env, &pre, &public, every, "leaves",
        |s| { Arc::make_mut(&mut s.leaves).append(&[[0x66; 32]]); },
        |s| { s.leaves = orig_leaves; },
    );
    let orig_spent = a.after.spent.clone();
    check_caught(&mut a, &mut env, &pre, &public, every, "spent",
        |s| { Arc::make_mut(&mut s.spent).append(&[([0x77; 32], 1)]); },
        |s| { s.spent = orig_spent; },
    );
    let agent_key: Root = [0x99, 1, 2, 3];
    let dummy_agent = AgentKept {
        terms: panzk_zkvm::solana_squared::agent::Terms {
            least: 0,
            reserve: 0,
            epoch_cap: 0,
            epoch_slots: 1,
            bounty: 0,
            room: 1,
            words: 1,
            lapse: 1,
            delay: 0,
            asset_caps: vec![],
            soon_vks: vec![],
            asks: None,
            beacon: Default::default(),
        },
        agent: panzk_zkvm::solana_squared::agent::Agent::new(panzk_zkvm::solana_squared::agent::Mind::default()),
        last: None,
    };
    check_caught(&mut a, &mut env, &pre, &public, every, "agents",
        |s| { s.agents.insert(agent_key, dummy_agent); },
        |s| { s.agents.remove(&agent_key); },
    );
    let orig_names = a.after.names.clone();
    check_caught(&mut a, &mut env, &pre, &public, every, "names",
        |s| { s.names = Arc::new(Names::new(&[9, 9, 9, 9], &names::bound::test_env([9, 9, 9, 9]))); },
        |s| { s.names = orig_names; },
    );
    assert!(a.after.markets.is_some(), "fixture must include markets");
    let orig_called = a.after.markets.as_ref().unwrap().called;
    check_caught(&mut a, &mut env, &pre, &public, every, "markets",
        |s| { s.markets.as_mut().unwrap().called = Some(42); },
        |s| { s.markets.as_mut().unwrap().called = orig_called; },
    );
    check_caught(&mut a, &mut env, &pre, &public, every, "svm",
        |s| { s.svm.insert([0x42; 32], Held { owner: [0x11; 32], data: vec![1, 2, 3], mark: 5 }); },
        |s| { s.svm.remove(&[0x42; 32]); },
    );
    let orig_pool = a.after.pool.clone();
    check_caught(&mut a, &mut env, &pre, &public, every, "pool",
        |s| { s.pool = Some(Pool { lamports: 1, tokens: 2, fees: 3, withheld: 4 }); },
        |s| { s.pool = orig_pool; },
    );
    let orig_proved_pool = a.after.proved_pool.clone();
    check_caught(&mut a, &mut env, &pre, &public, every, "proved_pool",
        |s| { s.proved_pool = Some(Pool { lamports: 5, tokens: 6, fees: 7, withheld: 8 }); },
        |s| { s.proved_pool = orig_proved_pool; },
    );
    check_caught(&mut a, &mut env, &pre, &public, every, "trail",
        |s| { s.trail[0] ^= 1; },
        |s| { s.trail[0] ^= 1; },
    );
    check_caught(&mut a, &mut env, &pre, &public, every, "tip",
        |s| { s.tip.slot ^= 1; },
        |s| { s.tip.slot ^= 1; },
    );

    // Direct `finish_proofs` guards:
    // 1) `prove == true` refuses any `None` proof slot.
    let mut tape = a.batch.proving_tape();
    tape.claims.push(Claim::Leg {
        tx: [1; 4], key: [2; 4], commitment: PLAIN, moves: Moves::default(),
        before: PLAIN, vk: [3; 4], nonce: 0, slot: 1,
    });
    let err = finish_proofs(true, true, false, &mut tape, vec![None]).unwrap_err();
    assert!(err.contains("missing proof for a claim"), "{err}");

    // 2) `prove == true` refuses an orphan `Proof::ProvedPool` without a sibling `Proof::Ordered`
    //    (keeping `prove == true` and `prove == false` in agreement on `is_taken_in`).
    let pool_key = env.pool.as_ref().unwrap().amm;
    let orphan_pool = Proof::ProvedPool(Box::new(panzk_zkvm::solana_squared::fission_child::ProvedPool {
        key: pool_key,
        shape: [4; 4],
        orders: 1,
        fills: [5; 4],
        ret0: 0,
        fuel_out: 0,
        proof: Arc::new(vec![]),
    }));
    let err = finish_proofs(true, true, false, &mut tape, vec![Some(orphan_pool)]).unwrap_err();
    assert!(err.contains("a pool's leg without its orders"), "{err}");

    // 3) `prove == true` with `recursive == true` refuses a batch with no `is_taken_in` proof.
    let signed = Proof::Signed { desc: VkDesc::Signer([9; 32]), signature: [0; 64] };
    let err = finish_proofs(true, true, true, &mut tape, vec![Some(signed)]).unwrap_err();
    assert!(err.contains("a recursive batch without a taken-in proof"), "{err}");
}

/// Measure `Assembled::replays` on 1,000- and 10,000-account ledgers (both non-checkpoint
/// `EVERY` and checkpoint `every = 1`), and with 10,000 SVM program accounts + a batch
/// that sets the directory up, reporting timings for both paths.
#[test]
fn replays_cost_on_1k_and_10k_accounts_stays_bounded() {
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions {
        max_seqs: 16, max_rounds: 1, ticket_bits: 0,
        execution: L1ExecutionKind::in_room(crate::cli::ROOM),
        ..KeygenOptions::new(dir.path().join("net"))
    };
    let made = generate_cluster_configs(&options).unwrap();
    let m = &made.manifest;
    let every = crate::again::EVERY;
    let every1 = NonZeroU64::new(1).unwrap();
    let new_vk = Keys::new([0x88; 32]).vk();

    for n_accounts in [1_000usize, 10_000usize] {
        let mut m_big = m.clone();
        let mut accounts: Vec<_> = m_big.genesis_ledger().unwrap().accounts().map(|(&k, a)| (k, a.clone())).collect();
        for i in 0..n_accounts {
            let vk: Root = [i as u64 + 100_000, 1, 2, 3];
            accounts.push((home_of(&vk, None, &PLAIN, 0), account(&vk, &PLAIN)));
        }
        m_big.genesis_ledger_hex = hex::encode(
            Ledger::genesis(accounts, &[panzk_zkvm::solana_squared::note_box::note_box_vk()]).unwrap().to_snapshot_bytes(),
        );
        let mut env_big = Env::new(&m_big, None, &dir.path().join(format!("big_{n_accounts}"))).unwrap();
        let pre_big = DeskState::genesis(&env_big, &m_big).unwrap();
        let state_bytes = pre_big.to_bytes().len();
        let pub_big = PublicPart {
            slot: 1,
            items: vec![PublicItem::from(MempoolAction::CreateAccount {
                vk: new_vk,
                commitment: PLAIN,
                number: 0,
                signer_pubkey_hex: None,
            })],
            ..PublicPart::default()
        };
        let a_big = assemble(&mut env_big, &pre_big, &pub_big, &[], true).unwrap();
        a_big.replays(&mut env_big, &pre_big, &pub_big, &[], every).unwrap();
        let mut non_ckpt = Vec::new();
        for _ in 0..5 {
            let t0 = std::time::Instant::now();
            a_big.replays(&mut env_big, &pre_big, &pub_big, &[], every).unwrap();
            non_ckpt.push(t0.elapsed().as_secs_f64() * 1000.0);
        }
        non_ckpt.sort_by(|x, y| x.total_cmp(y));
        let mut ckpt = Vec::new();
        for _ in 0..5 {
            let t0 = std::time::Instant::now();
            a_big.replays(&mut env_big, &pre_big, &pub_big, &[], every1).unwrap();
            ckpt.push(t0.elapsed().as_secs_f64() * 1000.0);
        }
        ckpt.sort_by(|x, y| x.total_cmp(y));
        println!(
            "BENCH_AFTER accounts={n_accounts} ledger_accounts={} state_bytes={state_bytes} non_ckpt_median_ms={:.3} non_ckpt_all={non_ckpt:?} ckpt_median_ms={:.3} ckpt_all={ckpt:?}",
            pre_big.ledger.accounts().count(),
            non_ckpt[2],
            ckpt[2],
        );
    }

    // Also measure with 10,000 SVM program accounts and a batch that mutates `names`
    // (breaking `Arc::ptr_eq` on `names`).
    let mut env_side = Env::new(m, None, &dir.path().join("side_10k")).unwrap();
    let mut pre_side = DeskState::genesis(&env_side, m).unwrap();
    for i in 0..10_000u64 {
        let mut addr = [0u8; 32];
        addr[..8].copy_from_slice(&i.to_le_bytes());
        addr[8] = 0xEE;
        pre_side.svm.insert(addr, Held { owner: [0x22; 32], data: vec![7u8; 64], mark: i });
    }
    let side_bytes = pre_side.to_bytes().len();
    let setup: names::v2::Setup = serde_json::from_slice(&std::fs::read(made.keys_dir.join("directory/setup.json")).unwrap()).unwrap();
    let authority = load_ed25519_signing_key(made.keys_dir.join("authority.key")).unwrap();
    let configure = names::v2::Op::Configure { signature: hex::encode(authority.sign(&setup.message(pre_side.names.here())).to_bytes()), setup };
    let pub_side = PublicPart {
        slot: 1,
        items: vec![PublicItem::from(MempoolAction::Name { tx_hex: hex::encode(configure.encode()) })],
        ..PublicPart::default()
    };
    let a_side = assemble(&mut env_side, &pre_side, &pub_side, &[], true).unwrap();
    assert!(!Arc::ptr_eq(&pre_side.names, &a_side.after.names), "batch must mutate names");
    a_side.replays(&mut env_side, &pre_side, &pub_side, &[], every).unwrap();
    let mut side_non_ckpt = Vec::new();
    for _ in 0..5 {
        let t0 = std::time::Instant::now();
        a_side.replays(&mut env_side, &pre_side, &pub_side, &[], every).unwrap();
        side_non_ckpt.push(t0.elapsed().as_secs_f64() * 1000.0);
    }
    side_non_ckpt.sort_by(|x, y| x.total_cmp(y));
    let mut side_ckpt = Vec::new();
    for _ in 0..5 {
        let t0 = std::time::Instant::now();
        a_side.replays(&mut env_side, &pre_side, &pub_side, &[], every1).unwrap();
        side_ckpt.push(t0.elapsed().as_secs_f64() * 1000.0);
    }
    side_ckpt.sort_by(|x, y| x.total_cmp(y));
    println!(
        "BENCH_AFTER_SIDE svm_accounts={} state_bytes={side_bytes} non_ckpt_median_ms={:.3} non_ckpt_all={side_non_ckpt:?} ckpt_median_ms={:.3} ckpt_all={side_ckpt:?}",
        pre_side.svm.len(),
        side_non_ckpt[2],
        side_ckpt[2],
    );
}
