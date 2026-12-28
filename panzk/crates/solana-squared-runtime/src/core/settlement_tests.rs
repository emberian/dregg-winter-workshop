// SPDX-License-Identifier: AGPL-3.0-or-later
//! The nodes of a custody network make a batch, and its committee signs what it settles as with its one-time keys: a sequencer, its members and a prover, over messages, before a vault in LiteSVM.
use std::collections::{BTreeMap, VecDeque};

use dsig_solana_wire::bridge_vault::{Handoff, SettleStatementV3, VERIFIED_RECEIPT_V3_MIN_LEN};
use dsig_solana_wire::field::Ext3;
use panzk_zkvm::solana_squared::step::approval::{Approval, settlement_word};
use sha2::{Digest as _, Sha256};

use super::{BroadcastTarget, NodeCore, NodeEffect, NodeIn, Role, execute_prover_job};
use crate::cli::{GeneratedCluster, KeygenOptions, bootstrap_l1_with_verifier, generate_cluster_configs};
use crate::config::{L1ExecutionKind, RoleConfig};
use crate::l1::BridgeHandoffWire;
use crate::l1::clean::qax_tests::handover_circuit;
use crate::l1::clean::{Frame, Kind, Rotation};
use crate::l1::{InMemoryLiteSvmL1, L1Adapter as _};
use crate::quorum_seat::{Part, Quorum, SeatKeys, Settlement, joined, nonce_of};
use crate::wire::{PeerId, ProverJob, WireMsg, WsEvent};

struct Bus {
    made: GeneratedCluster,
    l1: InMemoryLiteSvmL1,
    nodes: BTreeMap<PeerId, NodeCore>,
    queue: VecDeque<(PeerId, NodeIn)>,
    now: u64,
    /// The member whose settlement signatures are lost on the way, and how many were.
    loses: Option<u32>,
    lost: u32,
    /// Every settlement signature that a member sent, by member.
    sent: Vec<(u32, String)>,
    /// Every signature of a settlement of several batches: the member, the first and last batch.
    spans: Vec<((u32, u64, u64), String)>,
    /// The batches whose headers the sequencer had certified.
    certified: Vec<u64>,
    custody: Vec<ProverJob>,
    submissions: Vec<crate::l1::L1Action>,
    lost_reply: Option<WireMsg>,
    /// What of a message its receiver gets: nothing, or something else than was sent.
    drops: Option<Tamper>,
}

type Tamper = Box<dyn FnMut(PeerId, PeerId, WireMsg) -> Option<WireMsg>>;

impl Bus {
    fn up(&mut self, p: PeerId) {
        let path = match p {
            PeerId::Sequencer => &self.made.sequencer,
            PeerId::Committee(i) => &self.made.committee[i as usize],
            _ => &self.made.provers[0],
        };
        let node = NodeCore::open(&RoleConfig::load(path).unwrap(), &self.made.manifest).unwrap();
        self.nodes.insert(p, node);
        self.queue.push_back((p, NodeIn::L1Observed(self.l1.observe_vault().unwrap())));
    }

    fn send(&mut self, from: PeerId, to: PeerId, mut msg: WireMsg) {
        if let WireMsg::HeaderSignatureReply { member, settlement_signature_hex: Some(_), .. } = &msg
            && self.loses == Some(*member)
        {
            self.lost_reply = Some(msg.clone());
        }
        if let WireMsg::HeaderSignatureReply { member, settlement_signature_hex, .. } = &mut msg {
            self.sent.extend(settlement_signature_hex.clone().map(|s| (*member, s)));
            if self.loses == Some(*member) && settlement_signature_hex.take().is_some() {
                self.lost += 1;
            }
        }
        if let WireMsg::SpanSigned { member, first, last, signature_hex } = &msg {
            self.spans.push(((*member, *first, *last), signature_hex.clone()));
        }
        let Some(msg) = (match &mut self.drops { Some(f) => f(from, to, msg), None => Some(msg) }) else { return };
        self.queue.push_back((to, NodeIn::Net { from, msg }));
    }

    /// The members' answers to whoever asks them to sign `first..=last`.
    fn ask(&mut self, first: u64, last: u64) -> BTreeMap<u32, String> {
        self.spans.clear();
        for p in self.nodes.keys().copied().collect::<Vec<_>>() {
            if !matches!(p, PeerId::Committee(_)) {
                continue;
            }
            let input = NodeIn::Net { from: PeerId::Sequencer, msg: WireMsg::AskSpan { first, last } };
            match self.nodes.get_mut(&p).unwrap().handle(input) {
                Ok(effects) => self.carry(p, effects),
                Err(e) => println!("{p:?} refused: {e}"),
            }
        }
        self.spans.iter().map(|((m, l, v), s)| { assert_eq!((*l, *v), (first, last)); (*m, s.clone()) }).collect()
    }

    fn carry(&mut self, p: PeerId, effects: Vec<NodeEffect>) {
        for e in effects {
            match e {
                NodeEffect::Send { to, msg } => self.send(p, to, msg),
                NodeEffect::Broadcast { target, msg } => {
                    let to = |q: &PeerId| match target {
                        BroadcastTarget::AllCommittee => matches!(q, PeerId::Committee(_)),
                        BroadcastTarget::AllProvers => matches!(q, PeerId::Prover(_)),
                        _ => false,
                    };
                    let all: Vec<_> = self.nodes.keys().copied().filter(|q| *q != p && to(q)).collect();
                    all.into_iter().for_each(|q| self.send(p, q, msg.clone()));
                }
                NodeEffect::RunProverJob(job @ ProverJob::Custody { .. }) => {
                    assert_eq!(p, PeerId::Prover(0));
                    self.custody.push(job);
                }
                // On first observation a fresh sequencer asks to clean up abandoned uploads.
                NodeEffect::SubmitL1(crate::l1::L1Action::Tidy) => {}
                NodeEffect::SubmitL1(action) => self.submissions.push(action),
                NodeEffect::RunProverJob(job @ ProverJob::OffchainStepBatch { .. }) => {
                    let out = execute_prover_job(&job, self.made.manifest.bin_profile(), 0, false).unwrap();
                    self.queue.push_back((p, NodeIn::ProverCompleted(out)));
                }
                NodeEffect::MakeKeys(job) => self.queue.push_back((p, NodeIn::KeysMade(job.run().unwrap()))),
                NodeEffect::RunProverJob(job) => self.queue.push_back((p, NodeIn::ProverFailed { job_id: job.id() })),
                NodeEffect::WsBroadcast(WsEvent::BatchCertified { seq, .. }) if p == PeerId::Sequencer => self.certified.push(seq),
                NodeEffect::RpcReply { resp: super::RpcResponse::Err(e), .. } => println!("{:>6} {p:?} answers: {e}", self.now),
                NodeEffect::WsBroadcast(WsEvent::WatchtowerAlert { kind, detail }) => println!("{:>6} {p:?} says {kind}: {detail}", self.now),
                _ => {}
            }
        }
    }

    /// Let time pass until `done`, for a minute at the most.
    fn until(&mut self, what: &str, done: impl Fn(&Self) -> bool) {
        let end = self.now + 60_000;
        while !done(self) {
            assert!(self.now < end, "{what}: the sequencer says {}", self.nodes[&PeerId::Sequencer].status());
            self.now += 100;
            let seen = self.l1.observe_vault().unwrap();
            if self.now % 1_000 == 0 {
                self.nodes.keys().for_each(|p| self.queue.push_back((*p, NodeIn::L1Observed(seen.clone()))));
            }
            for p in self.nodes.keys().copied().collect::<Vec<_>>() {
                self.queue.push_back((p, NodeIn::Tick { now_ms: self.now, l1_slot: seen.slot }));
            }
            while let Some((p, input)) = self.queue.pop_front() {
                let Some(node) = self.nodes.get_mut(&p) else { continue };
                match node.handle(input) {
                    Ok(effects) => self.carry(p, effects),
                    Err(e) => println!("{:>6} {p:?} refused: {e}", self.now),
                }
            }
        }
    }

    fn approval(&self, seq: u64) -> Option<(SettleStatementV3, [u8; 32], Approval)> {
        let node = &self.nodes[&PeerId::Sequencer];
        let Role::Sequencer(s) = &node.of else { panic!("a sequencer") };
        s.approval(&node.common, seq).map(|(s, a)| (s.statement, s.data, a))
    }
}

fn cluster(dir: &std::path::Path, max_seqs: u64) -> GeneratedCluster {
    network(dir, max_seqs, format!("open:{}", hex::encode([7; 32])))
}

fn network(dir: &std::path::Path, max_seqs: u64, room: String) -> GeneratedCluster {
    generate_cluster_configs(&KeygenOptions {
        custody: true,
        pool: false,
        execution: L1ExecutionKind::in_room(room),
        max_rounds: 4,
        max_seqs,
        ticket_bits: 0,
        tickets: 0,
        relays: Some(0),
        ..KeygenOptions::new(dir.join("net"))
    })
    .unwrap()
}

/// **A custody network goes on when its keys' epoch ends.** The members say their next keys, the last batch of the epoch hands the vault to them, L1 installs them with that settlement, and the next batch
/// is made and signed under them, by the members' new keys of votes as well. No member takes the vault's new committee for a stranger's.
///
/// The verifier is of a circuit of the hand-over's schedule, and what the members sign is checked beside it as the custody book checks it.
#[test]
fn the_network_goes_on_under_the_next_keys() {
    let dir = tempfile::tempdir().unwrap();
    let mut made = cluster(dir.path(), 2);
    let inst = made.manifest.clone().name_ledger().unwrap().instance();
    let next = {
        let file = |c| RoleConfig::load(c).unwrap().step_key_file.unwrap();
        let keys = made.committee.iter().map(|c| SeatKeys::open(&file(c), &inst).unwrap().vk(1)).collect();
        Quorum::each(keys, 3).unwrap().root()
    };
    let p = made.manifest.custody.as_mut().unwrap();
    // An epoch of two batches has none that could bring the members' next windows' keys, so the vault is handed over without any.
    let rotation = Rotation { committee: next, epoch_key_hash: [0; 32] };
    let circuit = handover_circuit(rotation.commitment());
    (p.batch_circuit, p.escape_circuit) = (circuit.key_id(|b| Sha256::digest(b).into()), [0x63; 32]);
    let verifier = crate::vault_program::decider_of(None).unwrap().expect("emit solift/decider");
    let l1 = bootstrap_l1_with_verifier(&made.manifest, crate::vault_program::LEAN, &made.keys_dir, Some(&verifier)).unwrap();
    let first = l1.head().unwrap().committee;
    let mut b = Bus { made, l1, nodes: BTreeMap::new(), queue: VecDeque::new(), now: 0, loses: None, lost: 0, sent: vec![], spans: vec![], certified: vec![], custody: vec![], submissions: vec![], lost_reply: None, drops: None };
    (0..4).map(PeerId::Committee).chain([PeerId::Sequencer, PeerId::Prover(0)]).for_each(|p| b.up(p));
    for seq in 0..3 {
        b.l1.enqueue(Kind::Deposit, [0x71; 32], 1_500_000, None, &[], None).unwrap();
        b.until(&format!("the committee's word for batch {seq}"), |b| b.approval(seq).is_some());
        let (statement, data, a) = b.approval(seq).unwrap();
        let head = b.l1.head().unwrap();
        assert_eq!((head.batch, head.committee, head.epoch), if seq == 2 { (2, next, 1) } else { (seq, first, 0) });
        a.check(&head.committee, &settlement_word(&statement, &data, a.nonce, &inst)).unwrap();
        let frame = Frame { batch: seq, statement, rotation: (seq == 1).then_some(rotation) };
        assert_eq!(statement.next_committee_or_enc_update, frame.rotation.map_or([0; 32], |r| r.commitment()));
        let mut witness = [Ext3::ZERO; 32];
        witness[0] = if seq == 1 { Ext3::ONE } else { Ext3::ZERO };
        let proof = b.l1.prove_decider_settlement(&frame, &circuit, &witness).unwrap();
        let at = b.l1.verify_external(&proof, VERIFIED_RECEIPT_V3_MIN_LEN, false).unwrap();
        b.l1.settle_receipt(at, &frame).unwrap();
        b.l1.warp_slots(b.made.manifest.slot_len).unwrap();
    }
    assert_eq!(b.l1.head().unwrap().batch, 3);
    b.until("every member is in the second epoch with its keys", |b| {
        (0..4).all(|i| {
            let node = &b.nodes[&PeerId::Committee(i)];
            let Role::Committee(s) = &node.of else { panic!("a member") };
            let says = s.status(&node.common);
            node.common.com.roster.epoch == 1 && says["keys_of_epochs"].as_array().is_some_and(|k| k.contains(&1.into()))
        })
    });
    // What the vault has is the entry that the members signed; a vault that went to somebody else is seen as that.
    let node = &b.nodes[&PeerId::Committee(0)].common;
    let entry = *node.terms.as_ref().unwrap().last();
    let mut seen = b.l1.observe_vault().unwrap();
    assert_eq!(seen.roster.to_handoff().unwrap().members_root, next);
    node.stands(&mut seen).unwrap();
    assert!(seen.roster.to_handoff().unwrap() == entry && seen.trail != [0; 32]);
    let strange = Handoff { epoch: 2, members_root: [9; 32], ..entry };
    let mut taken = crate::l1::L1VaultSnapshot { roster: BridgeHandoffWire::from_handoff(&strange), ..seen };
    node.stands(&mut taken).unwrap();
    assert!(taken.roster.to_handoff().unwrap() == strange && !node.is_ours(&strange));
}

/// **The committee's word for a settlement comes with its signatures of the header**, and is one that the vault's committee root stands for. A word that is lost is asked for again when the header is long
/// certified, and a member that was started again in between gives the same one.
#[test]
fn the_seats_sign_what_a_batch_settles_as() {
    let dir = tempfile::tempdir().unwrap();
    let mut made = cluster(dir.path(), 4);
    let p = made.manifest.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit) = ([1; 32], [2; 32]);
    let l1 = bootstrap_l1_with_verifier(&made.manifest, crate::vault_program::LEAN, &made.keys_dir, Some(crate::vault_program::LEAN)).unwrap();
    l1.enqueue(Kind::Deposit, [0x71; 32], 1_500_000, None, &[], None).unwrap();
    let members = made.committee.len() as u32;
    let quorum = made.manifest.handoff().unwrap().quorum;
    assert_eq!((members, quorum), (4, 3));
    let mut b = Bus { made, l1, nodes: BTreeMap::new(), queue: VecDeque::new(), now: 0, loses: Some(1), lost: 0, sent: vec![], spans: vec![], certified: vec![], custody: vec![], submissions: vec![], lost_reply: None, drops: None };
    // One member is away, so the word of each of the others is needed.
    (0..quorum).map(PeerId::Committee).chain([PeerId::Sequencer, PeerId::Prover(0)]).for_each(|p| b.up(p));

    b.until("the header of batch 0 is certified", |b| b.certified == [0] && b.lost > 0);
    assert!(b.approval(0).is_none(), "one word is lost");
    b.nodes.remove(&PeerId::Committee(1));
    b.up(PeerId::Committee(1));
    b.loses = None;
    b.until("the word of the one that lost it", |b| b.approval(0).is_some());

    let (s, data, a) = b.approval(0).unwrap();
    let head = b.l1.head().unwrap();
    assert_eq!((s.instance_id, s.pre_root, s.consumed_to, s.consumed_inbox_chain), (b.l1.vault_address, head.state, 1, head.tip));
    assert!((s.proved_committee_root, s.next_committee_or_enc_update) == (head.committee, [0; 32]) && s.l1_ref_slot >= b.l1.inbox_record(0).unwrap().posted_slot && s.l1_ref_slot <= head.slot);
    let inst = b.nodes[&PeerId::Sequencer].common.env.inst;
    assert_eq!(a.nonce, nonce_of(&b.made.manifest.vault_shares(), 0, 0).unwrap());
    a.check(&head.committee, &settlement_word(&s, &data, a.nonce, &inst)).unwrap();
    // It is their word for the data of the header that they certified, and for no other.
    let strip = b.nodes[&PeerId::Sequencer].common.views[&0].header.zoda;
    assert_eq!(data, panzk_zkvm::solana_squared::batch::data_root(&strip));
    assert!(a.check(&head.committee, &settlement_word(&s, &[9; 32], a.nonce, &inst)).is_err());
    // Whatever a member sent, before its restart and after it, is one signature.
    for i in 0..quorum {
        let mut all: Vec<_> = b.sent.iter().filter(|x| x.0 == i).map(|x| &x.1).collect();
        assert!(!all.is_empty());
        all.dedup();
        assert_eq!(all.len(), 1, "member {i}");
    }
}

/// **Batches that settle at once have one word of the committee**, which each member gives by itself, of what it certified, and which is the same whenever it is asked for. A member that was started again gives none
/// of batches from before, and gives the word of each batch alone as ever.
#[test]
fn the_seats_sign_what_two_batches_settle_as_at_once() {
    let dir = tempfile::tempdir().unwrap();
    let mut made = cluster(dir.path(), 8);
    let p = made.manifest.custody.as_mut().unwrap();
    (p.batch_circuit, p.escape_circuit) = ([1; 32], [2; 32]);
    let l1 = bootstrap_l1_with_verifier(&made.manifest, crate::vault_program::LEAN, &made.keys_dir, Some(crate::vault_program::LEAN)).unwrap();
    let mut b = Bus { made, l1, nodes: BTreeMap::new(), queue: VecDeque::new(), now: 0, loses: None, lost: 0, sent: vec![], spans: vec![], certified: vec![], custody: vec![], submissions: vec![], lost_reply: None, drops: None };
    (0..4).map(PeerId::Committee).chain([PeerId::Sequencer, PeerId::Prover(0)]).for_each(|p| b.up(p));
    for seq in 0..2 {
        b.l1.enqueue(Kind::Deposit, [0x71; 32], 1_500_000 + seq, None, &[], None).unwrap();
        b.until(&format!("the committee's word for batch {seq}"), |b| b.approval(seq).is_some());
        // The next batch is of a later slot.
        b.l1.warp_slots(b.made.manifest.slot_len).unwrap();
    }
    let (shares, inst) = (b.made.manifest.vault_shares(), b.nodes[&PeerId::Sequencer].common.env.inst);
    let parts: Vec<Part> = (0..2)
        .map(|seq| {
            let (statement, data, a) = b.approval(seq).unwrap();
            Part { seq, settlement: Settlement { statement, data, nonce: a.nonce, word: settlement_word(&statement, &data, a.nonce, &inst) }, exits: vec![] }
        })
        .collect();
    let both = joined(&shares, &inst, &parts).unwrap();
    let head = b.l1.head().unwrap();
    assert_eq!((head.batch, both.statement.pre_root, both.statement.post_root), (0, head.state, parts[1].settlement.statement.post_root));
    assert_eq!((both.statement.consumed_to, both.statement.consumed_inbox_chain), (2, b.l1.inbox_record(1).unwrap().chain));

    let words = b.ask(0, 1);
    assert_eq!(words.len(), 4);
    assert_eq!(b.ask(0, 1), words, "asked again, a member gives the same");
    let quorum = b.nodes[&PeerId::Sequencer].common.quorum_at(1).unwrap().unwrap();
    let by = words.iter().map(|(i, s)| (*i, panzk_zkvm::solana_squared::step::Signature::from_bytes(&hex::decode(s).unwrap()).unwrap())).collect();
    let a = quorum.approval(&by, both.nonce).unwrap();
    a.check(&head.committee, &both.word).unwrap();
    // It is no word for either batch alone.
    for p in &parts {
        assert!(p.settlement.nonce != both.nonce && a.check(&head.committee, &p.settlement.word).is_err());
    }
    // Four batches there are not, and one batch is signed with its header.
    assert!(b.ask(0, 3).is_empty() && b.ask(0, 0).is_empty() && b.ask(1, 2).is_empty());

    b.nodes.remove(&PeerId::Committee(1));
    b.up(PeerId::Committee(1));
    let after = b.ask(0, 1);
    assert_eq!(after.keys().copied().collect::<Vec<_>>(), [0, 2, 3]);
    assert!(after.iter().all(|(i, s)| words[i] == *s));
}

#[path = "forced_tests.rs"]
mod forced_tests;

#[path = "executions_tests.rs"]
mod executions;

mod custody {
    use super::*;
    use crate::l1::L1Action;
    use panzk_zkvm::solana_squared::step::closed::custody::Custody;

    /// Start a real network with one absent member and lose a second member's settlement signature, but deliver
    /// its header signature. Sending the wrong word must not unlock an assignment. Then let the original through.
    fn approved(dir: &std::path::Path, circuit: [u8; 32], verifier: &[u8]) -> (Bus, ProverJob, Frame) {
        let mut made = network(dir, 4, format!("custody:{}", hex::encode(circuit)));
        let p = made.manifest.custody.as_mut().unwrap();
        (p.batch_circuit, p.escape_circuit) = (circuit, [0xe3; 32]);
        let l1 = bootstrap_l1_with_verifier(&made.manifest, crate::vault_program::LEAN, &made.keys_dir, Some(verifier)).unwrap();
        l1.enqueue(Kind::Deposit, [0x71; 32], 1_500_000, None, &[], None).unwrap();
        let before = l1.head().unwrap();
        assert_eq!((before.batch, before.consumed, before.total), (0, 0, 1));
        assert!(!before.can_self_propose());
        let mut b = Bus {
            made, l1, nodes: BTreeMap::new(), queue: VecDeque::new(), now: 0, loses: Some(1), lost: 0, sent: vec![], spans: vec![],
            certified: vec![], custody: vec![], submissions: vec![], lost_reply: None, drops: None,
        };
        let (maker, worker) = (PeerId::Sequencer, PeerId::Prover(0));
        (0..3).map(PeerId::Committee).chain([maker, worker]).for_each(|p| b.up(p));
        b.until("the header alone", |b| b.certified.contains(&0) && b.lost > 0);
        let poll = |b: &mut Bus| {
            let msg = WireMsg::PollProverJob { prover_id: 0, within: Some((0, 0)) };
            let out = b.nodes.get_mut(&maker).unwrap().handle(NodeIn::Net { from: worker, msg }).unwrap();
            assert!(out.iter().any(|e| matches!(e, NodeEffect::Send { to, msg: WireMsg::ProverJobAssigned { job: None } } if *to == worker)));
            assert!(b.approval(0).is_none(), "a missing signature counted");
            assert_eq!(b.nodes[&maker].status()["standing"]["why"], "waiting for committee approval of the custody settlement");
            assert!(b.custody.is_empty(), "prover ran without approval");
            assert!(b.submissions.is_empty(), "L1 requests before approval: {:?}", b.submissions);
            assert_eq!(b.l1.head().unwrap(), before);
        };
        poll(&mut b);
        let mut other = b.lost_reply.clone().unwrap();
        let WireMsg::HeaderSignatureReply { settlement_signature_hex, .. } = &mut other else { unreachable!() };
        *settlement_signature_hex = Some(b.sent.iter().find(|(i, _)| *i == 0).unwrap().1.clone());
        let effects = b.nodes.get_mut(&maker).unwrap().handle(NodeIn::Net { from: PeerId::Committee(1), msg: other }).unwrap();
        assert!(effects.iter().any(|e| matches!(e, NodeEffect::WsBroadcast(WsEvent::WatchtowerAlert { kind, .. }) if kind == "settlement_signature")));
        b.carry(maker, effects);
        poll(&mut b);
        b.loses = None;
        let original = b.lost_reply.take().unwrap();
        b.queue.push_back((maker, NodeIn::Net { from: PeerId::Committee(1), msg: original }));
        b.until("the approved batch at its prover", |b| !b.custody.is_empty());
        let node = b.nodes.get_mut(&maker).unwrap();
        let active = "a prover holds the settlement job for batch 0";
        assert_eq!(node.status()["standing"]["why"], active);
        let now = node.common.now_ms;
        // Do not poll: the old entry is still in the lease table.
        node.common.now_ms = now + 86_400_000;
        let expired = node.status();
        node.common.now_ms = now;
        assert_ne!(expired["standing"]["why"], active);
        assert_eq!(expired["proving"], serde_json::json!([]));
        assert_eq!(b.custody.len(), 1);
        let job = b.custody.pop().unwrap();
        let job: ProverJob = serde_json::from_slice(&serde_json::to_vec(&job).unwrap()).unwrap();
        let frame = crate::core::custody::frame(&job).unwrap();
        let (statement, data, approval) = b.approval(0).unwrap();
        let header = b.nodes[&maker].common.header_at(0).unwrap();
        assert_eq!(data, panzk_zkvm::solana_squared::batch::data_root(&header.zoda));
        assert_eq!((approval.threshold, approval.members.len(), approval.members.iter().filter(|(_, s)| s.is_some()).count()), (3, 4, 3));
        let inst = &b.nodes[&maker].common.env.inst;
        approval.check(&before.committee, &settlement_word(&statement, &data, approval.nonce, inst)).unwrap();
        let mut wrong_data = data;
        wrong_data[0] ^= 1;
        assert!(approval.check(&before.committee, &settlement_word(&statement, &wrong_data, approval.nonce, inst)).is_err());
        // The very same change in the book's advice, with the members' original signatures.
        let ProverJob::Custody { arena, .. } = &job else { unreachable!() };
        let root = dsig_solana_wire::claim_run::dg(&data);
        let at = arena.windows(4).position(|w| w == root).expect("the batch's data root");
        let mut changed = arena.clone();
        changed[at] ^= 1;
        assert!(Custody::run_input(&statement, changed).is_err());
        assert_eq!(b.l1.head().unwrap(), before);
        assert_eq!(frame.statement, statement);
        assert_eq!(statement.post_root[..], header.post_state[..32]);
        assert_ne!(statement.post_root, before.state);
        assert_eq!((statement.pre_root, statement.consumed_to, statement.consumed_inbox_chain), (before.state, 1, before.tip));
        assert!(b.submissions.is_empty());
        (b, job, frame)
    }

    /// No level-zero approval can be completed. Members still have both
    /// certified bodies and sign the combined word in response to the poll.
    #[test]
    fn the_sequencer_gathers_two_batches_and_advances_one_vault_record() {
        let dir = tempfile::tempdir().unwrap();
        let circuit = handover_circuit([0; 32]);
        let name = circuit.key_id(|b| Sha256::digest(b).into());
        let mut made = network(dir.path(), 8, format!("custody:{}", hex::encode(name)));
        let p = made.manifest.custody.as_mut().unwrap();
        (p.batch_circuit, p.escape_circuit) = (name, [0xe3; 32]);
        let verifier = crate::vault_program::decider_of(None).unwrap().expect("emit solift/decider");
        let l1 = bootstrap_l1_with_verifier(&made.manifest, crate::vault_program::LEAN, &made.keys_dir, Some(&verifier)).unwrap();
        let mut b = Bus {
            made, l1, nodes: BTreeMap::new(), queue: VecDeque::new(), now: 0, loses: Some(1), lost: 0, sent: vec![], spans: vec![],
            certified: vec![], custody: vec![], submissions: vec![], lost_reply: None, drops: None,
        };
        let maker = PeerId::Sequencer;
        (0..3).map(PeerId::Committee).chain([maker, PeerId::Prover(0)]).for_each(|p| b.up(p));
        for seq in 0..2 {
            b.l1.enqueue(Kind::Deposit, [0x71; 32], 1_500_000 + seq, None, &[], None).unwrap();
            b.until("two certified headers", |b| b.certified.contains(&seq));
            assert!(b.approval(seq).is_none());
            b.l1.warp_slots(b.made.manifest.slot_len).unwrap();
        }
        b.until("a joint approval at the prover", |b| !b.custody.is_empty());
        assert_eq!(b.nodes[&maker].status()["standing"]["why"], "a prover holds the span job for batches 0 through 1");
        assert_eq!(b.custody.len(), 1);
        for i in 0..3 {
            assert!(b.spans.iter().any(|(key, _)| *key == (i, 0, 1)));
        }
        let job = b.custody.pop().unwrap();
        let frame = crate::core::custody::frame(&job).unwrap();
        let ProverJob::Custody { arena, .. } = job else { unreachable!() };
        Custody::run_input(&frame.statement, arena).unwrap();
        let head = b.l1.head().unwrap();
        let s = frame.statement;
        assert_eq!((frame.batch, s.pre_root, s.consumed_to, s.consumed_inbox_chain), (0, head.state, 2, head.tip));
        assert_eq!(s.post_root[..], b.nodes[&maker].common.header_at(1).unwrap().post_state[..32]);
        // Exercise the receipt path with the handover test circuit. The
        // independent execution above checked the real signed custody book.
        let mut witness = [Ext3::ZERO; 32];
        witness[0] = Ext3::ONE;
        let proof = b.l1.prove_decider_settlement(&frame, &circuit, &witness).unwrap();
        let at = b.l1.verify_external(&proof, VERIFIED_RECEIPT_V3_MIN_LEN, false).unwrap();
        b.l1.settle_receipt(at, &frame).unwrap();
        assert_eq!(b.l1.head().unwrap().batch, 1);
        b.until("the next header number after a span", |b| b.nodes[&maker].common.l1.as_ref().is_some_and(|l| l.seq == 2));
        assert_eq!(b.nodes[&maker].common.custody_batch, 1);
        // Restart both sides of the assignment. The next single header
        // is number two, while the next outbox is number one.
        b.loses = None;
        for who in [maker, PeerId::Prover(0)] {
            b.nodes.remove(&who);
            b.up(who);
        }
        b.l1.enqueue(Kind::Deposit, [0x72; 32], 1_500_002, None, &[], None).unwrap();
        b.l1.warp_slots(b.made.manifest.slot_len).unwrap();
        b.until("a single approval after the span", |b| !b.custody.is_empty());
        let job = b.custody.pop().unwrap();
        let next = crate::core::custody::frame(&job).unwrap();
        assert_eq!((next.batch, next.statement.pre_root, next.statement.consumed_to), (1, s.post_root, 3));
        assert_eq!(next.statement.post_root[..], b.nodes[&maker].common.header_at(2).unwrap().post_state[..32]);
        let ProverJob::Custody { arena, .. } = job else { unreachable!() };
        Custody::run_input(&next.statement, arena).unwrap();
        {
            let mut seen = b.l1.observe_vault().unwrap();
            let c = &mut b.nodes.get_mut(&maker).unwrap().common;
            let (shelf, previous, old) = (c.shelf.take(), c.views.remove(&1), c.l1.take());
            c.stands(&mut seen).unwrap();
            assert_eq!((seen.seq, seen.trail), (2, c.header_at(2).unwrap().trail));
            (c.shelf, c.l1) = (shelf, old);
            if let Some(v) = previous { c.views.insert(1, v); }
        }
        witness[0] = Ext3::ZERO; // The handover fixture takes zero on the third inbox prefix.
        let proof = b.l1.prove_decider_settlement(&next, &circuit, &witness).unwrap();
        let at = b.l1.verify_external(&proof, VERIFIED_RECEIPT_V3_MIN_LEN, false).unwrap();
        b.l1.settle_receipt(at, &next).unwrap();
        b.until("the next logical head", |b| b.nodes[&maker].common.l1.as_ref().is_some_and(|l| l.seq == 3));
        assert_eq!(b.nodes[&maker].common.custody_batch, 2);
    }

    #[test]
    fn only_the_signed_batch_reaches_the_custody_book() {
        let dir = tempfile::tempdir().unwrap();
        let (b, job, frame) = approved(dir.path(), [1; 32], crate::vault_program::LEAN);
        let ProverJob::Custody { arena, .. } = job else { unreachable!() };
        let mut other = frame.statement;
        other.post_root[0] ^= 1;
        assert!(Custody::run_input(&other, arena.clone()).is_err());
        let run = Custody::run_input(&frame.statement, arena).unwrap();
        let counts = panzk_zkvm::sem_vm::SemTileCounts::of(&run);
        assert!(counts.fits(&panzk_zkvm::solana_squared::step::closed::custody_room::ROOM.counts().unwrap()), "{counts:?}");
        assert_eq!(b.l1.head().unwrap().batch, 0);
    }

    #[test]
    #[ignore = "proves the custody room and runs the emitted last-proof verifier on LiteSVM"]
    fn the_prover_settles_one_approved_batch_by_its_checked_receipt() {
        let book = panzk_zkvm::solana_squared::step::closed::custody::custody_book();
        let path = crate::core::custody::artifacts();
        let rows = std::fs::read(path.join("last_proof.rows")).unwrap();
        let k = dsig_lastproof::circuit::Circuit::read(&rows).unwrap().k;
        let plan = std::fs::read_to_string(path.join(format!("wired-{k}.plan"))).unwrap();
        eprintln!("custody book {} regions {}, {}", hex::encode(book.book_digest()), book.regions().len(), plan.lines().nth(2).unwrap());
        let name = std::fs::read_to_string(path.join("last_proof.name")).unwrap();
        let circuit = crate::config::decode_hex_exact("last proof", name.trim()).unwrap();
        let verifier = crate::vault_program::last_proof_of(Some(&path.join("last_proof.so"))).unwrap().unwrap();
        let dir = tempfile::tempdir().unwrap();
        let (mut b, job, expected) = approved(dir.path(), circuit, &verifier);
        let proof = execute_prover_job(&job, b.made.manifest.bin_profile(), 0, false).unwrap();
        let worker = PeerId::Prover(0);
        let effects = b.nodes.get_mut(&worker).unwrap().handle(NodeIn::ProverCompleted(proof)).unwrap();
        b.carry(worker, effects);
        assert_eq!(b.submissions.len(), 1);
        let action = b.submissions.pop().unwrap();
        let L1Action::SettleExternal { frame, proof, state_size, pair } = &action else { panic!("expected the verifier upload") };
        assert_eq!(*frame, expected);
        let before = b.l1.head().unwrap();
        assert!(!before.can_self_propose());
        // Interrupt between verification and submission. The ordinary action must resume from this exact checked receipt.
        let mut damaged = proof.clone();
        damaged[320] ^= 1;
        assert!(b.l1.verify_external(&damaged, *state_size, false).is_err());
        assert_eq!(b.l1.head().unwrap(), before);
        let at = b.l1.verify_external(proof, *state_size, false).unwrap();
        let receipt = b.l1.account(&at.into()).unwrap().unwrap();
        assert_eq!(receipt.owner, b.made.manifest.custody.as_ref().unwrap().decider);
        assert_eq!(&receipt.data[..8], &2u64.to_le_bytes());
        assert_eq!(receipt.data[8..40], circuit);
        assert_eq!(receipt.data[136..392], frame.bytes());
        assert_eq!(receipt.data[392..448], [0; 56]);
        for word in 0..32 {
            let mut wrong = *frame;
            let mut public = frame.bytes();
            public[8 * word] ^= 1;
            wrong.statement = SettleStatementV3::from_bytes(&public).unwrap();
            assert!(b.l1.settle_receipt(at, &wrong).is_err(), "changed statement word {word}");
        }
        let unchanged = b.l1.head().unwrap();
        assert_eq!((unchanged.state, unchanged.batch), (before.state, before.batch));
        let now_ms = b.now + 4 * b.nodes[&worker].common.retry_ms();
        let effects = b.nodes.get_mut(&worker).unwrap().handle(NodeIn::Tick { now_ms, l1_slot: before.slot }).unwrap();
        assert!(!effects.iter().any(|e| matches!(e, NodeEffect::RunProverJob(_) | NodeEffect::Send { msg: WireMsg::PollProverJob { .. }, .. })));
        b.carry(worker, effects);
        let [retry @ L1Action::SettleExternal { frame: again, proof: bytes, state_size: size, pair: retried }] = b.submissions.as_slice() else { panic!("expected one retry") };
        assert_eq!((again, bytes, size, retried), (frame, proof, state_size, pair));
        assert_eq!(*pair, Some((receipt.owner, circuit)));
        let units = b.l1.execute_action(retry).unwrap();
        let after = b.l1.head().unwrap();
        assert_eq!((after.batch, after.state, after.consumed), (before.batch + 1, expected.statement.post_root, 1));
        assert_eq!(after.committee, before.committee);
        eprintln!("batch {} → {}, root {}, verifier receipt {}, settle {units}", before.batch, after.batch, hex::encode(after.state), hex::encode(at));
        assert!(b.l1.settle_receipt(at, frame).is_err());
        assert!(b.l1.execute_action(&action).is_err());
        let last = b.l1.head().unwrap();
        assert_eq!((last.batch, last.state, last.consumed), (after.batch, after.state, after.consumed));
        let seen = b.l1.observe_vault().unwrap();
        for peer in [worker, PeerId::Sequencer] {
            let node = b.nodes.get_mut(&peer).unwrap();
            let mut out = node.handle(NodeIn::L1Observed(seen.clone())).unwrap();
            out.extend(node.handle(NodeIn::Tick { now_ms: now_ms + 4 * node.common.retry_ms(), l1_slot: seen.slot }).unwrap());
            assert!(!out.iter().any(|e| matches!(e, NodeEffect::SubmitL1(L1Action::SettleExternal { .. }))));
        }
    }
}

#[path = "closings_tests.rs"]
mod closings_tests;
