// SPDX-License-Identifier: AGPL-3.0-or-later
//! The nodes of a network that runs the counter's program: a message goes from the vault's queue to a prover, over the nodes' own messages and before a vault in
//! LiteSVM. The proofs themselves are made in `tests/programs_live.rs`.
use super::*;
use crate::config::{ProgramAccount, ProgramEntry};
use panzk_zkvm::solana_squared::evidence::{Instruction, message};
use serde_json::json;
use solana_signer::Signer as _;

const COUNTERS: [u8; 32] = [0xc0; 32];
const COUNTER: [u8; 32] = [0xc1; 32];
const TOKEN: [u8; 32] = panzk_zkvm::solana_slot::partial_zk::SPL_TOKEN_PROGRAM_ID;

fn programs() -> Vec<ProgramEntry> {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../..");
    let entry = |address: [u8; 32], path: &str| ProgramEntry { address_hex: hex::encode(address), elf_hex: hex::encode(std::fs::read(root.join(path)).unwrap()) };
    vec![entry(COUNTERS, "dsig-v2/crates/crossing-counter-sbf/artifacts/crossing_counter.so"), entry(TOKEN, "solana-lift/programs/spl_token.so")]
}

/// Who pays for the test's own transactions on Solana, and so signs its messages.
fn payer(made: &GeneratedCluster) -> [u8; 32] {
    crate::config::load_solana_keypair(made.keys_dir.join("payer.key")).unwrap().pubkey().to_bytes()
}

/// A network with a counter of its payer's, at 3, that has lamports; and the payer has some.
fn counting(dir: &std::path::Path) -> Bus {
    let o = KeygenOptions {
        custody: true,
        pool: false,
        programs: programs(),
        execution: crate::config::KeygenRoom::Pinned(L1ExecutionKind::custody_span_of(&hex::encode([1; 32])).unwrap()),
        max_rounds: 4,
        max_seqs: 4,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(dir.join("net"))
    };
    // The payer's key is made by keygen, and the counter is the payer's: so the account is put there afterwards.
    let mut made = generate_cluster_configs(&o).unwrap();
    let payer = payer(&made);
    let counter = ProgramAccount { address_hex: hex::encode(COUNTER), owner_hex: hex::encode(COUNTERS), data_hex: hex::encode([&payer[..], &3u64.to_le_bytes()].concat()) };
    crate::cli::begin_with(&mut made.manifest, vec![counter]).unwrap();
    made.manifest.save(&made.network).unwrap();
    let p = made.manifest.custody.as_mut().unwrap();
    assert!(p.allow_forced_public_tx, "the vault takes messages");
    (p.batch_circuit, p.escape_circuit) = ([1; 32], [0xe3; 32]);
    let l1 = bootstrap_l1_with_verifier(&made.manifest, crate::vault_program::LEAN, &made.keys_dir, Some(crate::vault_program::LEAN)).unwrap();
    for (to, lamports) in [(COUNTER, 5_000_000), (payer, 5_000_000)] {
        l1.enqueue(Kind::Deposit, to, lamports, None, &[], None).unwrap();
    }
    Bus {
        made, l1, nodes: BTreeMap::new(), queue: VecDeque::new(), now: 0, loses: None, lost: 0, sent: vec![], spans: vec![],
        certified: vec![], custody: vec![], submissions: vec![], lost_reply: None, drops: None,
    }
}

fn count(b: &Bus, nonce: u64, by: u8) -> Vec<u8> {
    let payer = payer(&b.made);
    let ix = Instruction { program: COUNTERS, accounts: vec![(COUNTER, false, true), (payer, true, false)], data: vec![by] };
    message(&b.made.manifest.programs_chain().unwrap(), nonce, &payer, &[ix])
}

fn post(b: &Bus, m: &[u8]) {
    let payer = payer(&b.made);
    b.l1.enqueue(Kind::Public, payer, 0, None, m, None).unwrap();
}

#[test]
fn each_post_returns_its_own_queue_position() {
    let dir = tempfile::tempdir().unwrap();
    let b = counting(dir.path());
    let me = payer(&b.made);
    let msg = count(&b, 12, 1);
    // Two deposits precede the calls. Only their accompanying credit differs.
    for (seq, credit) in [(2, 5_000), (3, 7_000)] {
        let entry = crate::message_cli::enqueue(&b.l1, &me, credit, &msg).unwrap();
        assert_eq!(entry, seq);
        let r = b.l1.inbox_record(entry).unwrap();
        assert_eq!((r.kind, r.recipient, r.refund, r.amount), (Kind::Public, me, me, credit));
        assert_eq!(r.payload, msg);
    }
}

fn counted(b: &Bus) -> u64 {
    let data = &b.nodes[&PeerId::Sequencer].common.state().svm[&COUNTER].data;
    u64::from_le_bytes(data[32..40].try_into().unwrap())
}

/// The evidence book reads the chain that the nodes run, and whoever writes a message names the same one.
#[test]
fn the_evidence_book_reads_the_chain_of_the_network() {
    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        custody: true,
        pool: false,
        programs: programs(),
        execution: crate::config::KeygenRoom::Pinned(L1ExecutionKind::custody_span_of(&hex::encode([1; 32])).unwrap()),
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(dir.path().join("net"))
    })
    .unwrap();
    let chain = made.manifest.solana_chain().unwrap().unwrap();
    panzk_zkvm::solana_squared::step::sbpf_evidence_book::opening(&chain).unwrap();
    assert_eq!(made.manifest.programs_chain().unwrap().digest(), chain.digest());
}

/// A message from the queue is run by every node and reaches the prover with what it needs to run it again, and nothing that it has to believe: with another message, other
/// accounts or another result in it, the job is refused before anything is proved.
#[test]
fn a_prover_runs_a_program_again_and_refuses_a_false_result() {
    let dir = tempfile::tempdir().unwrap();
    let mut b = counting(dir.path());
    post(&b, &count(&b, 1, 7));
    (0..4).map(PeerId::Committee).chain([PeerId::Sequencer, PeerId::Prover(0)]).for_each(|p| b.up(p));
    b.until("the approved batch at its prover", |b| !b.custody.is_empty());
    assert_eq!(counted(&b), 10);
    let job: ProverJob = serde_json::from_slice(&serde_json::to_vec(&b.custody.pop().unwrap()).unwrap()).unwrap();
    let m = &b.made.manifest;
    let inst = m.step_chain().unwrap().instance();
    let taken = |job: &ProverJob| {
        let ProverJob::Custody { span: Some(span), .. } = crate::core::custody::local_job(m, job.clone()).unwrap() else { panic!("no span") };
        span
    };
    let runs: Vec<usize> = taken(&job).again(&inst).unwrap().iter().map(|(_, _, runs)| runs.len()).collect();
    assert_eq!(runs.iter().sum::<usize>(), 1);
    let ProverJob::Custody { arena, .. } = &job else { unreachable!() };
    assert!(arena.is_empty());

    // The same job by a node that says something else of the run.
    let span = serde_json::to_value(&job).unwrap()["span"].clone();
    let at = runs.iter().position(|n| *n == 1).unwrap();
    let shown = hex::decode(span["batches"][at]["runs_hex"][0].as_str().unwrap()).unwrap();
    let edited = |f: &dyn Fn(&mut panzk_zkvm::solana_squared::evidence::SolanaProof)| {
        let mut p = crate::wire::decode_claim_proof(&shown).unwrap();
        let panzk_zkvm::solana_squared::evidence::Proof::Solana(s) = &mut p else { panic!("not a run") };
        f(s);
        let mut v = serde_json::to_value(&job).unwrap();
        v["span"]["batches"][at]["runs_hex"][0] = json!(hex::encode(crate::wire::encode_claim_proof(&p).unwrap()));
        taken(&serde_json::from_value(v).unwrap()).again(&inst).unwrap_err()
    };
    let other = count(&b, 1, 8);
    assert!(edited(&|s| s.message = other.clone()).contains("does not do what the batch says"));
    let counter = |s: &panzk_zkvm::solana_squared::evidence::SolanaProof| s.before.iter().position(|a| a.pubkey == COUNTER).unwrap();
    assert!(edited(&|s| { let i = counter(s); s.before[i].data[32] += 1; }).contains("does not do what the batch says"));
    assert!(edited(&|s| { let i = counter(s); s.before[i].lamports += 1; }).contains("does not do what the batch says"));
    // A batch whose claim nothing shows.
    let mut v = serde_json::to_value(&job).unwrap();
    v["span"]["batches"][at]["runs_hex"] = json!([]);
    assert!(taken(&serde_json::from_value(v).unwrap()).again(&inst).unwrap_err().contains("nothing shows"));
    // And the job that was not changed is still good.
    assert_eq!(taken(&job).again(&inst).unwrap().len(), runs.len());
}

/// A node says of a message whether it will run before it is sent. One that has no proof is taken by no batch, and those before it are.
#[test]
fn a_message_without_a_proof_is_refused_before_it_is_in_a_batch() {
    let dir = tempfile::tempdir().unwrap();
    let mut b = counting(dir.path());
    (0..4).map(PeerId::Committee).chain([PeerId::Sequencer, PeerId::Prover(0)]).for_each(|p| b.up(p));
    b.until("the deposits", |b| b.nodes[&PeerId::Sequencer].common.state().ledger.inbox == 2);
    let ask = |b: &Bus, m: &[u8]| crate::core::executions::checked(&b.nodes[&PeerId::Sequencer].common, m, 0);
    let good = count(&b, 1, 7);
    let would = ask(&b, &good).unwrap();
    assert_eq!(would["fee"], 5_000);
    let after = would["accounts"].as_array().unwrap().iter().find(|a| a["address"] == hex::encode(COUNTER)).unwrap();
    assert!(after["data_hex"].as_str().unwrap().ends_with(&hex::encode(10u64.to_le_bytes())));
    // The counter refuses to count by nothing.
    let fails = count(&b, 2, 0);
    assert!(ask(&b, &fails).is_err());
    assert_eq!(counted(&b), 3, "asking changes nothing");

    post(&b, &good);
    post(&b, &fails);
    b.until("the good one", |b| b.nodes[&PeerId::Sequencer].common.state().ledger.inbox == 3);
    assert_eq!(counted(&b), 10);
    assert!(ask(&b, &good).unwrap_err().contains("has run already"));
    let end = b.now + 5_000;
    b.until("some more time", |b| b.now >= end);
    let node = &b.nodes[&PeerId::Sequencer];
    assert_eq!(node.common.state().ledger.inbox, 3, "no batch has the one that fails");
    let entry = |n| crate::core::executions::entry(&node.common, n).map(|v| v["status"].clone());
    assert_eq!((entry(2), entry(3)), (Ok(json!("in a batch")), Ok(json!("waiting"))));
    assert!(entry(4).is_err());
}
