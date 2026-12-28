// SPDX-License-Identifier: AGPL-3.0-or-later
//! Let committee work proceed while a direct proof waits for a worker.
//! When the inbox needs the next batch too, settle both at once in LiteSVM.
use super::*;
use dsig_solana_wire::{keccak::HostKeccak256, ledger_run};
use panzk_zkvm::sem_vm::SemTileCounts;
use panzk_zkvm::solana_squared::step::{closed::mosaic, home_of};
use solana_squared_node::l1::{Warrant, room_name};
use solana_squared_node::wire::{AcrossLeg, AcrossProof, ProverJob, decode_proving_tape};

const WORKER: u32 = solana_squared_node::prove::OUTSIDE;

// Poll the maker only when this worker can start. Process the same messages
// as an outside prover, retaining the offered tape and the resulting action.
fn work(s: &mut Sim, maker: u32, msg: WireMsg) -> Vec<NodeEffect> {
    let p = PeerId::Producer(maker);
    s.nodes.get_mut(&p).unwrap().as_mut().unwrap()
        .handle(NodeIn::Net { from: PeerId::Prover(WORKER), msg }).unwrap()
}

fn poll(s: &mut Sim, maker: u32, within: Option<(u64, u64)>) -> ProverJob {
    let mut job = None;
    for e in work(s, maker, WireMsg::PollProverJob { prover_id: WORKER, within }) {
        match e {
            NodeEffect::Send { to: PeerId::Prover(WORKER), msg: WireMsg::ProverJobAssigned { job: offered } } => job = offered,
            other => s.carry(PeerId::Producer(maker), other),
        }
    }
    job.unwrap_or_else(|| panic!("no job at {maker} for {within:?}: {}", s.producer(maker).status()))
}

fn prove(s: &mut Sim, maker: u32, job: &ProverJob) -> Vec<NodeEffect> {
    let start = Instant::now();
    let output = execute_prover_job(job, s.manifest.bin_profile(), WORKER, false).unwrap();
    println!("maker={maker} job={} prover={:?}", job.id(), start.elapsed());
    work(s, maker, WireMsg::SubmitProverOutput { output })
}

fn certify(s: &mut Sim, seq: u64) -> u32 {
    s.until("the next block is locked and opened", 60_000, |s| {
        s.blocks().len() > seq as usize && s.agree() &&
            s.live().filter_map(|(_, n)| n.head()).all(|h| h.seq > seq)
    });
    let maker = who(s, &s.blocks()[seq as usize].producer) as u32;
    let job = poll(s, maker, Some((seq, seq)));
    assert!(matches!(job, ProverJob::OffchainStepBatch { seq: n, .. } if n == seq));
    for e in prove(s, maker, &job) { s.carry(PeerId::Producer(maker), e); }
    s.until("committee headers and stake certificate on L1", 60_000, |s| {
        s.live().filter(|(p, _)| matches!(p, PeerId::Producer(_))).all(|(_, n)| {
            n.view().is_some_and(|v| v.header.seq == seq) && n.certificate(seq + 1).is_some()
        }) && s.l1.observe_vault().unwrap().certified.unwrap().statement().unwrap().number == seq + 1
    });
    maker
}

// The same fixed margin order as book::tests::venues_replay, signed by a
// funded user at the actual nonce and next ledger slot.
fn trade(s: &Sim, venue: Root, v: &mosaic::Transition) -> MempoolAction {
    let payer = user(0);
    let from = key_of(&address(&payer));
    let salt = [s.settled(), 5, 6, 7];
    let m = v.moves();
    let moves = Moves::lamports(-m.lamports);
    let node = s.producer(0);
    let claim = Claim::Leg {
        tx: tx_of(&salt, &[], [venue, from].into_iter()), key: from, commitment: PLAIN, before: PLAIN,
        vk: vk_of(&VkDesc::Signer(address(&payer))), moves, nonce: s.account(&payer).nonce,
        slot: node.head().unwrap().ledger.slot + 1,
    };
    let sig = payer.sign(&wide(&claim.digest(&node.env().inst).unwrap()));
    let order = AcrossLeg {
        account: venue, commitment: v.after(), lamports: m.lamports, asset: m.asset, amount: m.amount,
        shown: AcrossProof::Mosaic(hex::encode(v.node_bytes().unwrap())),
    };
    let pay = AcrossLeg {
        account: from, commitment: PLAIN, lamports: moves.lamports, asset: moves.asset, amount: moves.amount,
        shown: AcrossProof::Signed { signer_pubkey_hex: hex::encode(address(&payer)), signature_hex: hex::encode(sig.to_bytes()) },
    };
    MempoolAction::AcrossInstances { salt, legs: vec![order, pay], fee: 0 }
}

#[test]
fn mosaic_then_deposit_settle_in_one_direct_span() {
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions {
        producers: vec![30, 25, 20, 15, 10], seats: 16, two_gear: true, drawn: Some([57; 32]),
        max_seqs: 16, pool: false, provers: 0, ..KeygenOptions::new(dir.path().join("net"))
    };
    let mut s = Sim::with_prover(dir, options, None, true);
    s.fixed_link_ms = Some(50);
    s.l1_slot_ms = 400;
    assert!(s.prove && s.producer(0).env().proved);

    // Settle the fixture's funding and the new venue account first.
    let v = mosaic::Transition::margin(20, [12, 13, 20, 9], [8, 9]).unwrap();
    let venue = home_of(&v.vk(), None, &v.before(), 0);
    let create = MempoolAction::CreateAccount { vk: v.vk(), commitment: v.before(), number: 0, signer_pubkey_hex: None };
    let id = s.ask(PeerId::Producer(0), RpcRequest::SubmitAction { action: create });
    let setup = certify(&mut s, 0);
    s.replies[&id].as_ref().unwrap();
    let opening = poll(&mut s, setup, None);
    assert!(matches!(opening, ProverJob::L1TransparentSpan { first_seq: 0, last_seq: 0, .. }));
    for e in prove(&mut s, setup, &opening) { s.carry(PeerId::Producer(setup), e); }
    s.until("initial deposits settled", 60_000, |s| s.settled() == 1);
    s.run(2 * s.l1_slot_ms);
    let base = s.l1.observe_vault().unwrap();
    assert!(base.pending_deposits.is_empty());
    assert_eq!(base.seq, 1);
    let pre = s.producer(0).view().unwrap().state.ledger.root();
    let first = base.seq;
    let last = first + 1;
    let funded = s.lamports(&user(0));
    let action = trade(&s, venue, &v);
    let id = s.ask(PeerId::Producer(0), RpcRequest::SubmitAction { action });
    let maker = certify(&mut s, first);
    s.replies[&id].as_ref().unwrap();
    let order = s.producer(maker).view().unwrap().header;
    assert_eq!(order.inbox, base.inbox);
    assert_eq!(order.prev_state.as_slice(), base.state);
    assert_eq!(s.lamports(&user(0)), funded - v.moves().lamports as u64);
    let ledger = &s.producer(maker).view().unwrap().state.ledger;
    assert_eq!(ledger.get(&venue).unwrap().as_vk().unwrap().commitment, wide(&v.after()));
    let signed = s.producer(maker).certificate(first + 1).unwrap();
    assert_eq!(signed.named.header, order.digest(&HostKeccak256));

    let before = s.lamports(&user(1));
    let to = address(&user(1));
    let amount = 1_000;
    s.l1.deposit(amount, &solana_key(&to), None).unwrap();
    let posted = s.l1.observe_vault().unwrap();
    let [entry] = posted.pending_deposits.as_slice() else { panic!("one ordinary deposit") };
    assert_eq!((entry.index, entry.amount, entry.kind), (base.inbox, amount, ledger_run::VALUE));
    certify(&mut s, last);
    let end = s.producer(maker).view().unwrap().header;
    assert_eq!((end.seq, end.epoch, end.prev_state), (order.seq + 1, order.epoch, order.post_state));
    assert_eq!(end.inbox, entry.index + 1);
    assert_eq!(s.lamports(&user(1)), before + amount);
    let cert = s.producer(maker).certificate(last + 1).unwrap();
    assert_eq!(cert.named.header, end.digest(&HostKeccak256));

    // The snapshot uses a strict inequality. Advance the local vault's clock
    // from the entry's own posting slot and let the maker observe it.
    let boundary = entry.since + posted.window;
    assert!(posted.asks(boundary) <= order.inbox);
    let now = s.l1.observe_vault().unwrap().slot;
    assert!(now <= boundary);
    s.l1.warp_slots(boundary + 1 - now).unwrap();
    let due = s.l1.observe_vault().unwrap();
    assert_eq!((due.seq, due.inbox, due.asks(due.slot)), (first, order.inbox, end.inbox));
    assert_eq!(due.certified.as_ref().unwrap().statement().unwrap(), cert.named.statement);
    s.feed(PeerId::Producer(maker), NodeIn::L1Observed(due.clone()));
    let job = poll(&mut s, maker, None);
    let ProverJob::L1TransparentSpan { first_seq, last_seq, room_name: room, tape_wire_hex, .. } = &job else { panic!("expected the direct span") };
    assert_eq!((*first_seq, *last_seq, room_name(room)), (first, last, mosaic::ROOM));
    let tape = decode_proving_tape(&hex::decode(tape_wire_hex).unwrap()).unwrap();
    assert_eq!((tape.pre, tape.post), (pre, s.producer(maker).view().unwrap().state.ledger.root()));
    assert_eq!(tape.claims.len(), 2);
    v.check_node(&tape.claims[0]).unwrap();
    assert!(mosaic::has_walk(&tape.published()));
    let crossing = Crossing { to: key_of(&to), n: amount, kind: ledger_run::VALUE, data: ledger_run::carried(&key_of(&entry.back_pubkey), &[0; 4]) };
    assert_eq!(tape.deposits, [crossing]);
    assert!(tape.exits.is_empty());
    let used = SemTileCounts::of(&tape.run().unwrap());
    let capacity = mosaic::step_room().unwrap();
    assert!(used.fits(&capacity), "{used:?} vs {capacity:?}");
    println!("direct {first}..={last} epoch={} since={} window={} slot={} asks={} deposits={} used={used:?} capacity={capacity:?}",
        end.epoch, entry.since, due.window, due.slot, due.asks(due.slot), tape.deposits.len());
    println!("maker_statement={} end_certificate={}", hex::encode(signed.named.statement.to_bytes()), hex::encode(cert.to_bytes()));
    if std::env::var_os("SSQ_RECORD_VENUE_TAPE").is_some() { println!("tape_wire_hex={tape_wire_hex}"); }

    let effects = prove(&mut s, maker, &job);
    let mut settlements = effects.iter().filter_map(|e| if let NodeEffect::SubmitL1(a @ L1Action::SettleTrustlessProof { .. }) = e { Some(a) } else { None });
    let action = settlements.next().expect("selected settlement");
    assert!(settlements.next().is_none());
    let L1Action::SettleTrustlessProof { header, cert: Warrant::Stake { block }, between, proof_words, deposits, exits, shown, .. } = action else { panic!("stake warrant") };
    assert_eq!(header, &end);
    assert_eq!(block, &cert.named.block);
    assert_eq!(between, &[signed.named.header]);
    assert_eq!(deposits, &tape.deposits);
    assert!(exits.is_empty() && !proof_words.is_empty());
    assert_eq!(shown.as_ref().unwrap().calls.len(), 1);
    let start = Instant::now();
    let units = s.as_producer(maker as usize).execute_action(action).unwrap();
    println!("proof_words={} settlement={:?} units={units}", proof_words.len(), start.elapsed());
    let after = s.l1.observe_vault().unwrap();
    assert_eq!((after.seq, after.inbox, after.deposits_total_count), (last + 1, end.inbox, end.inbox));
    assert_eq!(after.state, end.post_state);
    assert_eq!(after.trail, end.leaves(&HostKeccak256));
    assert!(after.pending_deposits.is_empty());
}
