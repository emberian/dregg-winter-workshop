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
    counting_with(dir, programs())
}

fn counting_with(dir: &std::path::Path, programs: Vec<ProgramEntry>) -> Bus {
    let o = KeygenOptions {
        custody: true,
        pool: false,
        programs,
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

#[allow(dead_code)]
#[path = "../../../panzk-zkvm/tests/sbpf_evidence_book/maker.rs"]
mod refund_program;

/// A failure occupies its whole execution proof. Two already-paid calls
/// need two successive drafts even when the sequencer sees both at once.
#[test]
fn refund_node_splits_two_waiting_calls_and_certifies_both() {
    use dsig_solana_wire::ledger_run::{BACK, CALL};
    use panzk_zkvm::sbpf_zk_exec::{SbpfVersion, insn};
    use panzk_zkvm::solana_squared::step::claims::key_of;

    let dir = tempfile::tempdir().unwrap();
    let mut programs = programs();
    let target = [0x33; 32];
    let code = [insn::ldxdw(SbpfVersion::V0, 0, 1, 80), insn::add64_imm(0, -5_000_000), insn::exit()];
    programs.push(ProgramEntry { address_hex: hex::encode(target), elf_hex: hex::encode(refund_program::v0_elf(&code)) });
    let mut b = counting_with(dir.path(), programs);
    defer_settlement(&mut b);
    let maker = PeerId::Sequencer;
    (0..4).map(PeerId::Committee).chain([maker, PeerId::Prover(0)]).for_each(|p| b.up(p));
    b.until("the certified funding batch", |b| b.certified.contains(&0));
    let who = payer(&b.made);
    let key = key_of(&who);
    let chain = b.made.manifest.programs_chain().unwrap();
    let before = b.nodes[&maker].common.state().ledger.get(&key).unwrap().clone();
    let calls = [(5_007, [0x41; 32]), (5_008, [0x42; 32])];
    // No tick, vault observation or network delivery between the two posts.
    for (amount, back) in calls {
        let ix = Instruction { program: target, accounts: vec![(who, true, true)], data: vec![7] };
        let msg = message(&chain, amount, &who, &[ix]);
        b.l1.enqueue(Kind::Public, who, amount, Some(back), &msg, None).unwrap();
    }
    assert_eq!(b.l1.head().unwrap().total, 4);
    for (i, (amount, back)) in calls.into_iter().enumerate() {
        let seq = 1 + i as u64;
        let entry = seq + 1;
        b.l1.warp_slots(b.made.manifest.slot_len).unwrap();
        b.until("a certified refund for the next call", |b| b.certified.contains(&seq));
        let node = &b.nodes[&maker].common;
        let view = &node.views[&seq];
        assert_eq!(view.state.ledger.inbox, entry + 1);
        assert_eq!(view.state.ledger.get(&key), Some(&before));
        let member = &b.nodes[&PeerId::Committee(0)].common;
        let strip = member.shelf.as_ref().unwrap().get(seq).unwrap();
        assert_eq!(strip.header, view.header);
        let (entries, exits) = crate::book::flows_of(&strip.data).unwrap();
        assert_eq!(entries.len(), 1);
        assert_eq!((entries[0].kind, entries[0].to, entries[0].n), (CALL, key, amount));
        assert_eq!(exits.len(), 1);
        assert_eq!((exits[0].kind, exits[0].recipient, exits[0].amount, exits[0].data), (BACK, back, amount, [entry, 0, 0, 0]));
    }
}

/// The paired proof fits beside an open step, but not a prior closing.
/// With all three entries waiting together, the sequencer must offer three
/// successive prefixes. Settlement proofs are tested in paid_pair_live.
#[test]
fn paired_calls_and_refund_get_separate_certified_batches() {
    use crate::core::executions::{Profile, checked};
    use dsig_solana_wire::ledger_run::{BACK, CALL};
    use panzk_zkvm::sbpf_zk_exec::{SbpfVersion, insn};

    let dir = tempfile::tempdir().unwrap();
    let mut names = programs();
    let target = [0x33; 32];
    let code = [insn::ldxdw(SbpfVersion::V0, 0, 1, 80), insn::add64_imm(0, -5_000_000), insn::exit()];
    names.push(ProgramEntry { address_hex: hex::encode(target), elf_hex: hex::encode(refund_program::v0_elf(&code)) });
    let mut b = counting_with(dir.path(), names);
    defer_settlement(&mut b);
    let maker = PeerId::Sequencer;
    (0..4).map(PeerId::Committee).chain([maker, PeerId::Prover(0)]).for_each(|p| b.up(p));
    b.until("funding", |b| b.certified.contains(&0));
    let who = payer(&b.made);
    let chain = b.made.manifest.programs_chain().unwrap();
    let add = |by| Instruction { program: COUNTERS, accounts: vec![(COUNTER, false, true), (who, true, false)], data: vec![by] };
    let first = message(&chain, 10, &who, &[add(2), add(3)]);
    let second = message(&chain, 11, &who, &[add(5), add(7)]);
    let refund = message(&chain, 12, &who, &[Instruction { program: target, accounts: vec![(who, true, true)], data: vec![7] }]);
    assert!(checked(&b.nodes[&maker].common, &first, 5_000).is_err());
    // Policy injection is local to this scheduler fixture. No changes to
    // the wire, the manifest or the registry of any actual node.
    for node in b.nodes.values_mut() {
        node.common.env.execution_profile = Profile::test_pair();
    }
    let ask = |m: &[u8]| checked(&b.nodes[&maker].common, m, 5_000);
    assert!(ask(&first).is_ok());
    assert!(ask(&second).is_ok());
    assert!(ask(&count(&b, 13, 1)).is_ok());
    assert_eq!(counted(&b), 3);
    let back = [0x42; 32];
    for (msg, n) in [(&first, 5_000), (&second, 5_000), (&refund, 5_007)] {
        b.l1.enqueue(Kind::Public, who, n, Some(back), msg, None).unwrap();
    }
    assert_eq!(b.l1.head().unwrap().total, 5);
    for (seq, expected) in [(1, 8), (2, 20), (3, 20)] {
        b.l1.warp_slots(b.made.manifest.slot_len).unwrap();
        b.until("one execution at a time", |b| b.certified.contains(&seq));
        let v = &b.nodes[&maker].common.views[&seq];
        assert_eq!(v.state.ledger.inbox, seq + 2);
        assert_eq!(counted(&b), expected);
        let member = &b.nodes[&PeerId::Committee(0)].common;
        let strip = member.shelf.as_ref().unwrap().get(seq).unwrap();
        assert_eq!(strip.header, v.header);
        let (payments, exits) = crate::book::flows_of(&strip.data).unwrap();
        assert_eq!(payments.len(), 1);
        assert_eq!(payments[0].kind, CALL);
        if seq < 3 {
            assert_eq!(payments[0].n, 5_000);
            assert!(exits.is_empty());
        } else {
            assert_eq!(exits.len(), 1);
            assert_eq!((exits[0].kind, exits[0].recipient, exits[0].amount, exits[0].data), (BACK, back, 5_007, [4, 0, 0, 0]));
        }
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

/// Another sender using the same key posts the same message after we
/// read the head. Once our send is confirmed the client gets no more
/// reads, as its record may have been consumed already.
#[test]
fn each_post_returns_its_own_queue_position() {
    use crate::l1::{L1Account, L1Rpc, Unlanded, VaultClient};
    use solana_address::Address as Pubkey;
    use solana_hash::Hash;
    use solana_transaction::versioned::VersionedTransaction;
    use std::sync::{Arc, atomic::{AtomicUsize, Ordering::SeqCst}};

    struct Race<'a> {
        other: &'a InMemoryLiteSvmL1,
        payer: [u8; 32],
        message: &'a [u8],
        attempts: AtomicUsize,
    }

    impl L1Rpc for Race<'_> {
        fn accounts(&self, keys: &[Pubkey]) -> Result<Vec<Option<L1Account>>, String> {
            assert!(self.attempts.load(SeqCst) < 2, "record scan after confirmation");
            self.other.rpc.accounts(keys)
        }
        fn heads(&self, keys: &[Pubkey], len: usize) -> Result<Vec<Option<L1Account>>, String> {
            assert!(self.attempts.load(SeqCst) < 2, "head read after confirmation");
            self.other.rpc.heads(keys, len)
        }
        fn owned(&self, program: &Pubkey, len: usize) -> Result<Vec<(Pubkey, L1Account)>, String> {
            self.other.rpc.owned(program, len)
        }
        fn rent_exempt_minimum(&self, len: usize) -> Result<u64, String> {
            self.other.rpc.rent_exempt_minimum(len)
        }
        fn latest_blockhash(&self) -> Result<Hash, String> {
            self.other.rpc.latest_blockhash()
        }
        fn submit(&self, tx: &VersionedTransaction) -> Result<u64, Unlanded> {
            if self.attempts.fetch_add(1, SeqCst) == 0 {
                self.other.enqueue(Kind::Public, self.payer, 5_000, None, self.message, None).unwrap();
            }
            self.other.rpc.submit(tx)
        }
    }

    let dir = tempfile::tempdir().unwrap();
    let b = counting(dir.path());
    let me = payer(&b.made);
    let msg = count(&b, 12, 1);
    let rpc = Arc::new(Race { other: &b.l1, payer: me, message: &msg, attempts: AtomicUsize::new(0) });
    let signer = crate::config::load_solana_keypair(b.made.keys_dir.join("payer.key")).unwrap();
    let client = VaultClient::new(rpc.clone(), &b.made.manifest, Some(Arc::new(signer)), None).unwrap();
    let entry = crate::message_cli::enqueue(&client, &me, 7_000, &msg).unwrap();
    assert_eq!(rpc.attempts.load(SeqCst), 2);
    assert_eq!(entry, 3);
    // Read through the independent observer. Two setup deposits preceded the calls.
    for (seq, credit) in [(2, 5_000), (3, 7_000)] {
        let r = b.l1.inbox_record(seq).unwrap();
        assert_eq!((r.kind, r.recipient, r.refund, r.amount), (Kind::Public, me, me, credit));
        assert_eq!(r.payload, msg);
    }
}

fn counted(b: &Bus) -> u64 {
    let data = &b.nodes[&PeerId::Sequencer].common.state().svm[&COUNTER].data;
    u64::from_le_bytes(data[32..40].try_into().unwrap())
}

#[test]
fn deployment_view_requires_a_matching_open_queue() {
    let dir = tempfile::tempdir().unwrap();
    let mut b = counting(dir.path());
    b.up(PeerId::Sequencer);
    let c = &b.nodes[&PeerId::Sequencer].common;
    let view = |head: Option<&crate::l1::L1VaultSnapshot>| c.state().programs_at_vault(&c.env, &c.execution, head);
    let mut v = crate::l1::L1Adapter::observe_vault(&b.l1).unwrap();
    assert_eq!(view(None)["queuedCalls"], false);
    let live = view(Some(&v));
    assert_eq!(live["queuedCalls"], true);
    assert_eq!(live["calls"], false);
    v.frozen = true;
    assert_eq!(view(Some(&v))["queuedCalls"], false);
    v.frozen = false;
    v.allow_forced_public_tx = false;
    assert_eq!(view(Some(&v))["queuedCalls"], false);
    v.allow_forced_public_tx = true;
    v.execution[0] ^= 1;
    assert_eq!(view(Some(&v))["queuedCalls"], false);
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

/// The bus collects custody jobs without finishing them. Keep the only
/// prover available for the next committee proof. All header signatures
/// still travel. The separate approvals to settle on L1 wait.
fn defer_settlement(b: &mut Bus) {
    b.drops = Some(Box::new(|_, _, mut msg| {
        match &mut msg {
            WireMsg::HeaderSignatureReply { settlement_signature_hex, .. } => *settlement_signature_hex = None,
            WireMsg::SpanSigned { .. } => return None,
            _ => {}
        }
        Some(msg)
    }));
}

/// A node says of a message whether it will run before it is sent. One that has no proof is taken by no batch, and those before it are.
#[test]
fn a_message_without_a_proof_is_refused_before_it_is_in_a_batch() {
    let dir = tempfile::tempdir().unwrap();
    let mut b = counting(dir.path());
    defer_settlement(&mut b);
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
    // The deposits already used one slot. Bus::until advances the
    // nodes' timers while the embedded Solana clock stays where it was.
    b.l1.warp_slots(b.made.manifest.slot_len).unwrap();
    b.until("the good one", |b| b.nodes[&PeerId::Sequencer].common.state().ledger.inbox == 3);
    assert_eq!(counted(&b), 10);
    assert!(b.certified.contains(&1), "the good prefix reached the committee");
    assert!(b.custody.is_empty(), "no unfinished L1 job has tied up the prover");
    assert!(ask(&b, &good).unwrap_err().contains("has run already"));
    // Give the remaining entry a slot of its own before checking refusal.
    b.l1.warp_slots(b.made.manifest.slot_len).unwrap();
    let end = b.now + 5_000;
    b.until("some more time", |b| b.now >= end);
    let node = &b.nodes[&PeerId::Sequencer];
    assert_eq!(node.common.state().ledger.inbox, 3, "no batch has the one that fails");
    let entry = |n| crate::core::executions::entry(&node.common, n).map(|v| v["status"].clone());
    assert_eq!((entry(2), entry(3)), (Ok(json!("in a batch")), Ok(json!("waiting"))));
    assert!(entry(4).is_err());
}
