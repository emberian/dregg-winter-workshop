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
use crate::quorum_seat::{Part, Quorum, SeatKeys, Settlement, joined, nonce_of, span_of};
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
    /// Every signature of a settlement of several batches: the member, the last batch, the level.
    spans: Vec<((u32, u64, u64), String)>,
    /// The batches whose headers the sequencer had certified.
    certified: Vec<u64>,
}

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
        if let WireMsg::HeaderSignatureReply { member, settlement_signature_hex, .. } = &mut msg {
            self.sent.extend(settlement_signature_hex.clone().map(|s| (*member, s)));
            if self.loses == Some(*member) && settlement_signature_hex.take().is_some() {
                self.lost += 1;
            }
        }
        if let WireMsg::SpanSigned { member, last, level, signature_hex } = &msg {
            self.spans.push(((*member, *last, *level), signature_hex.clone()));
        }
        self.queue.push_back((to, NodeIn::Net { from, msg }));
    }

    /// The members' answers to whoever asks them to sign the `2^level` batches that end with `last`.
    fn ask(&mut self, last: u64, level: u64) -> BTreeMap<u32, String> {
        self.spans.clear();
        for p in self.nodes.keys().copied().collect::<Vec<_>>() {
            if !matches!(p, PeerId::Committee(_)) {
                continue;
            }
            let input = NodeIn::Net { from: PeerId::Sequencer, msg: WireMsg::AskSpan { last, level } };
            match self.nodes.get_mut(&p).unwrap().handle(input) {
                Ok(effects) => self.carry(p, effects),
                Err(e) => println!("{p:?} refused: {e}"),
            }
        }
        self.spans.iter().map(|((m, l, v), s)| { assert_eq!((*l, *v), (last, level)); (*m, s.clone()) }).collect()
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
                // The proof that L1 checks is not what is looked at here.
                NodeEffect::RunProverJob(job @ ProverJob::OffchainStepBatch { .. }) => {
                    let out = execute_prover_job(&job, self.made.manifest.bin_profile(), 0, false).unwrap();
                    self.queue.push_back((p, NodeIn::ProverCompleted(out)));
                }
                NodeEffect::MakeKeys(job) => self.queue.push_back((p, NodeIn::KeysMade(job.run().unwrap()))),
                NodeEffect::RunProverJob(job) => self.queue.push_back((p, NodeIn::ProverFailed { job_id: job.id() })),
                NodeEffect::WsBroadcast(WsEvent::BatchCertified { seq, .. }) if p == PeerId::Sequencer => self.certified.push(seq),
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
    generate_cluster_configs(&KeygenOptions {
        custody: true,
        pool: false,
        execution: L1ExecutionKind::in_room(format!("open:{}", hex::encode([7; 32]))),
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
    p.epoch_key_hash = [0x5e; 32];
    let rotation = Rotation { committee: next, epoch_key_hash: p.epoch_key_hash };
    let circuit = handover_circuit(rotation.commitment());
    (p.batch_circuit, p.escape_circuit) = (circuit.key_id(|b| Sha256::digest(b).into()), [0x63; 32]);
    let verifier = crate::vault_program::decider_of(None).unwrap().expect("emit solift/decider");
    let l1 = bootstrap_l1_with_verifier(&made.manifest, crate::vault_program::LEAN, &made.keys_dir, Some(&verifier)).unwrap();
    let first = l1.head().unwrap().committee;
    let mut b = Bus { made, l1, nodes: BTreeMap::new(), queue: VecDeque::new(), now: 0, loses: None, lost: 0, sent: vec![], spans: vec![], certified: vec![] };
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
    let mut b = Bus { made, l1, nodes: BTreeMap::new(), queue: VecDeque::new(), now: 0, loses: Some(1), lost: 0, sent: vec![], spans: vec![], certified: vec![] };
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
    let mut b = Bus { made, l1, nodes: BTreeMap::new(), queue: VecDeque::new(), now: 0, loses: None, lost: 0, sent: vec![], spans: vec![], certified: vec![] };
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

    let words = b.ask(1, 1);
    assert_eq!(words.len(), 4);
    assert_eq!(b.ask(1, 1), words, "asked again, a member gives the same");
    let quorum = b.nodes[&PeerId::Sequencer].common.quorum_at(1).unwrap().unwrap();
    let by = words.iter().map(|(i, s)| (*i, panzk_zkvm::solana_squared::step::Signature::from_bytes(&hex::decode(s).unwrap()).unwrap())).collect();
    let a = quorum.approval(&by, both.nonce).unwrap();
    a.check(&head.committee, &both.word).unwrap();
    // It is no word for either batch alone.
    for p in &parts {
        assert!(p.settlement.nonce != both.nonce && a.check(&head.committee, &p.settlement.word).is_err());
    }
    // Four batches there are not, and one batch is signed with its header.
    assert!(span_of(&shares, 1, 2).is_none() && b.ask(1, 2).is_empty() && b.ask(1, 0).is_empty());

    b.nodes.remove(&PeerId::Committee(1));
    b.up(PeerId::Committee(1));
    let after = b.ask(1, 1);
    assert_eq!(after.keys().copied().collect::<Vec<_>>(), [0, 2, 3]);
    assert!(after.iter().all(|(i, s)| words[i] == *s));
}
