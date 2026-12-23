// SPDX-License-Identifier: AGPL-3.0-or-later
//! A member of the committee. It has its own two secrets: the Ed25519 key that signs headers, and the seed of its votes and ticket keys.
//!
//! It answers a message it answered before with the same bytes, from its log: the network may lose any answer. And it signs nothing new
//! before the log has it. A vote that did not reach the disk is taken back; a release that did not is kept and written again,
//! because the keys it is of are erased.

use std::collections::BTreeMap;

use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::blind_seq::{Ballot, BlindBatch, Member, Phase, StandSnapshot};

use super::observer::Follower;
use super::{
    BlindCert, Common, DeskState, Digest, Effects, HEADER_BYTES, PeerId, ReplayState, Strip, Value, Wal, WalRecord, WireMsg, cert_message, digest_of, json,
    keep, lane_of_hex, send, unhex, why,
};
use crate::book::{PublicPart, assemble};
use crate::wire::{
    Sequencing, decode_availability, decode_blind_batch, decode_blind_cert, decode_settled_step_batch, decode_ticket_key, decode_ticket_release, encode_ticket_key,
    encode_ticket_release, encode_vote,
};

/// Checkpoints in the log before the older ones are dropped from it.
const CHECKPOINTS: u32 = 32;

pub(super) struct Seat {
    member: Member,
    key: SigningKey,
    /// What the log says this member did.
    said: ReplayState,
    /// Releases made and not yet in the log.
    unwritten: BTreeMap<u64, WalRecord>,
    /// Locked batches: the root, and who holds the next number's tickets.
    locked: BTreeMap<u64, (Digest, Vec<[u8; 32]>)>,
    /// The state before each batch, of the last ones.
    before: BTreeMap<u64, DeskState>,
    checkpoints: u32,
    follows: Follower,
}

impl Seat {
    pub(super) fn open(c: &Common, mut member: Member, key: SigningKey, said: ReplayState) -> Result<Self, String> {
        if c.roster.get(member.index() as usize) != Some(&key.verifying_key().to_bytes()) {
            return Err("the key is not the member's in the roster".into());
        }
        for (seq, stand) in &said.committee_stands {
            member.restore_stand(*seq, stand.clone()).map_err(why)?;
        }
        let mut before = BTreeMap::from([(0, c.genesis.clone())]);
        if let Some((_, _, _, state)) = &said.latest_checkpoint {
            let s = DeskState::from_bytes(&c.env, state)?;
            before.insert(s.seq, s);
        }
        Ok(Seat { member, key, said, unwritten: BTreeMap::new(), locked: BTreeMap::new(), before, checkpoints: 0, follows: Follower::default() })
    }

    /// Get the published batches that did not reach this member.
    pub(super) fn tick(&mut self, c: &Common) -> Effects {
        self.follows.tick(c, Some(self.member.index()))
    }

    pub(super) fn status(&self) -> Value {
        json!({
            "member": self.member.index(), "votes": self.said.committee_votes.len(), "releases": self.said.committee_releases.len(),
            "headers_signed": self.said.committee_header_sigs.len(), "state_seq": self.before.last_key_value().map(|b| *b.0),
        })
    }

    fn vote_msg(vote: &[u8]) -> WireMsg {
        WireMsg::CastVote { vote_wire_hex: hex::encode(vote) }
    }

    /// Votes that were cast for the batch `root` at `seq`. A member whose part in a number is over helps with these alone.
    fn votes_again(&self, to: PeerId, seq: u64, root: &Digest) -> Effects {
        let all = self.said.committee_votes.range((seq, 0, Phase::Prevote)..=(seq, u8::MAX, Phase::Precommit));
        all.filter(|v| v.1.0 == *root).map(|v| send(to, Self::vote_msg(&v.1.1))).collect()
    }

    /// Log a ballot with the stand it leaves, then send it.
    fn cast(&mut self, wal: &mut Wal, to: PeerId, old: Option<StandSnapshot>, b: Ballot) -> Result<Effects, String> {
        let seq = b.lane.seq;
        let vote = self.member.sign(&[b]).pop().ok_or("a vote")?;
        let vote_wire = encode_vote(&vote);
        let stand = self.member.stand(seq).ok_or("a stand")?;
        let r = WalRecord::CommitteeBallot { seq, round: b.lane.round, phase: b.phase, batch_root: b.batch, stand, vote_wire: vote_wire.clone() };
        if let Err(e) = wal.append(&r) {
            self.member.restore_stand(seq, old.unwrap_or_default()).map_err(why)?;
            return Err(e.to_string());
        }
        self.said.apply(&r);
        Ok(vec![send(to, Self::vote_msg(&vote_wire))])
    }

    fn propose(&mut self, c: &Common, wal: &mut Wal, from: PeerId, lane: &str, batch: &str, a: &str, polka: Option<&str>) -> Result<Effects, String> {
        let lane = lane_of_hex(lane)?;
        let batch = decode_blind_batch(&unhex("a batch", batch)?).ok_or("not a batch")?;
        let root = batch.root();
        if let Some((was, vote)) = self.said.committee_votes.get(&(lane.seq, lane.round, Phase::Prevote)) {
            return if *was == root { Ok(vec![send(from, Self::vote_msg(vote))]) } else { Err("another batch has this round's prevote".into()) };
        }
        if self.said.committee_stands.get(&lane.seq).is_some_and(|s| s.released) {
            return Ok(self.votes_again(from, lane.seq, &root));
        }
        let (prev, holders) = match lane.seq.checked_sub(1) {
            None => ([0; 50], vec![]),
            // The sequencer shows the lock before with its next message.
            Some(s) => self.locked.get(&s).cloned().ok_or("the batch before is not one this member saw locked")?,
        };
        let a = decode_availability(&unhex("an opening", a)?).ok_or("not an opening")?;
        batch.check(&c.com, &prev, &holders, &a).map_err(why)?;
        let polka = polka.map(|p| decode_blind_cert(&unhex("a certificate", p)?).ok_or("not a certificate".to_string())).transpose()?;
        let old = self.member.stand(lane.seq);
        match self.member.prevote(&c.com, lane, &batch, polka.as_ref()) {
            Some(b) => self.cast(wal, from, old, b),
            None => Err("no prevote: another batch is locked, or the round is over".into()),
        }
    }

    fn polka(&mut self, c: &Common, wal: &mut Wal, from: PeerId, cert: &str) -> Result<Effects, String> {
        let polka = decode_blind_cert(&unhex("a certificate", cert)?).ok_or("not a certificate")?;
        let b = polka.ballot;
        if let Some((was, vote)) = self.said.committee_votes.get(&(b.lane.seq, b.lane.round, Phase::Precommit)) {
            return if *was == b.batch { Ok(vec![send(from, Self::vote_msg(vote))]) } else { Err("another batch has this round's precommit".into()) };
        }
        if self.said.committee_stands.get(&b.lane.seq).is_some_and(|s| s.released) {
            return Ok(self.votes_again(from, b.lane.seq, &b.batch));
        }
        let old = self.member.stand(b.lane.seq);
        match self.member.precommit(&c.com, &polka) {
            Some(b) => self.cast(wal, from, old, b),
            // It is locked in a later round, so this one is over for it.
            None => Ok(self.votes_again(from, b.lane.seq, &b.batch)),
        }
    }

    fn release(&mut self, c: &Common, wal: &mut Wal, from: PeerId, batch: &str, lock: &str) -> Result<Effects, String> {
        let batch = decode_blind_batch(&unhex("a batch", batch)?).ok_or("not a batch")?;
        let lock = decode_blind_cert(&unhex("a certificate", lock)?).ok_or("not a certificate")?;
        self.release_locked(c, wal, &batch, &lock)?;
        let seq = batch.lane.seq;
        let (round, _, release) = &self.said.committee_releases[&seq];
        let release_wire_hex = release.as_ref().map(hex::encode);
        Ok(vec![send(from, WireMsg::TicketReleaseReply { member: self.member.index(), seq, round: *round, release_wire_hex })])
    }

    /// See to it that this member's release of `batch`, which `lock` locks, is in the log.
    fn release_locked(&mut self, c: &Common, wal: &mut Wal, batch: &BlindBatch, lock: &BlindCert) -> Result<(), String> {
        let (seq, root) = (batch.lane.seq, batch.root());
        if let Some((_, was, _)) = self.said.committee_releases.get(&seq) {
            if *was != root {
                return Err("the keys of this number were given for another batch".into());
            }
        } else {
            if !self.unwritten.contains_key(&seq) {
                c.com.locks(lock, batch).map_err(why)?;
                let r = self.member.release(&c.com, lock, batch).map_err(why)?;
                let release_wire = r.as_ref().map(encode_ticket_release).transpose()?;
                let stand = self.member.stand(seq).ok_or("a stand")?;
                self.unwritten.insert(seq, WalRecord::CommitteeRelease { seq, round: batch.lane.round, batch_root: root, stand, release_wire });
            }
            let r = &self.unwritten[&seq];
            wal.append(r).map_err(|e| e.to_string())?;
            self.said.apply(r);
            self.unwritten.remove(&seq);
        }
        if !self.locked.contains_key(&seq) {
            // The root has all that the next batch is checked by.
            keep(&mut self.locked, seq, (root, batch.next.iter().map(|r| r.payer).collect()));
        }
        Ok(())
    }

    fn header_msg(&self, seq: u64) -> Option<WireMsg> {
        let (h, s) = self.said.committee_header_sigs.get(&seq)?;
        Some(WireMsg::HeaderSignatureReply { member: self.member.index(), seq, header_bytes_hex: hex::encode(h), signature_hex: hex::encode(s) })
    }

    #[allow(clippy::too_many_arguments)]
    fn certify(&mut self, c: &mut Common, wal: &mut Wal, from: PeerId, seq: u64, inbox: u64, pre_state: &str, settled: &str, how: &Sequencing) -> Result<Effects, String> {
        let settled = decode_settled_step_batch(&unhex("a batch", settled)?).ok_or("not a proved batch")?;
        let header: [u8; HEADER_BYTES] = settled.header.to_bytes();
        if let Some((was, _)) = self.said.committee_header_sigs.get(&seq) {
            if *was != header {
                return Err("another header has this member's signature".into());
            }
            return Ok(self.header_msg(seq).map(|m| send(from, m)).into_iter().collect());
        }
        let Some(pre) = self.before.get(&seq) else {
            // It was away. Whoever has the batch before has the state after it.
            let ask = WireMsg::SampleDa { seq: seq.checked_sub(1).ok_or("a number")?, include_full_data: true };
            return Ok(vec![send(from, ask.clone()), super::to_all(super::BroadcastTarget::AllCommittee, ask)]);
        };
        let pre = pre.clone();
        if hex::encode(pre.ledger.commitment()) != pre_state.to_ascii_lowercase() || pre.ledger.inbox != inbox {
            return Err("not the state this member has before the batch".into());
        }
        // It judges no payment of a treasury whose certificate it lacks. The others have it.
        let lacks = c.env.lacks(&pre.admitted)?;
        if !lacks.is_empty() {
            let ask = |(f, k): &crate::book::Admission| WireMsg::FetchAdmission { floor_hex: hex::encode(f), circuit_hex: hex::encode(k) };
            return Ok(lacks.iter().map(ask).flat_map(|m| [send(from, m.clone()), super::to_all(super::BroadcastTarget::AllCommittee, m)]).collect());
        }
        // The lock, and what it opens to.
        let batch = decode_blind_batch(&unhex("a batch", &how.batch_wire_hex)?).ok_or("not a batch")?;
        let lock = decode_blind_cert(&unhex("a certificate", &how.lock_cert_hex)?).ok_or("not a certificate")?;
        if batch.lane.seq != seq {
            return Err("a lock of another number".into());
        }
        c.com.locks(&lock, &batch).map_err(why)?;
        self.release_locked(c, wal, &batch, &lock)?;
        let public = unhex("a public part", &how.public_hex)?;
        if PublicPart::digest(&public) != batch.public {
            return Err("not the public part the committee locked".into());
        }
        let public = PublicPart::from_bytes(&public)?;
        self.queued(c, seq, inbox, &public)?;
        // A slot that is still to come would hold up every batch behind this one, on L1 too.
        let l1 = c.l1.as_ref().ok_or("this member has not seen L1 yet")?;
        if l1.slot_at(c.l1_slot.max(l1.slot)).is_none_or(|now| public.slot > now) {
            return Err(format!("slot {} has not begun", public.slot));
        }
        let mut keys = BTreeMap::new();
        for (t, l) in &how.ticket_keys {
            let l = l.iter().map(|k| decode_ticket_key(&unhex("a key", k)?).ok_or("not a key".to_string())).collect::<Result<Vec<_>, _>>()?;
            keys.insert(*t, l);
        }
        let releases = how.releases.iter().map(|r| decode_ticket_release(&unhex("a release", r)?).ok_or("not a release".to_string()));
        let releases = releases.collect::<Result<Vec<_>, _>>()?;
        let opened = c.com.open(&batch, &|t| Ok(keys.get(&t).cloned().unwrap_or_default()), &releases).map_err(why)?;
        let blind: Vec<_> = batch.orders.iter().cloned().zip(opened).collect();
        let made = assemble(&mut c.env, &pre, &public, &blind, false)?;
        if made.header != settled.header {
            return Err("the header is not of the batch that was locked".into());
        }
        c.env.prepare(settled.batch.claims.iter().zip(&settled.claims.proofs))?;
        settled.verify(&c.env.world, &c.env.of, &made.place, made.inbox, &pre.ledger.commitment())?;
        let after = c.state_of(&settled.header, &unhex("a state", &how.after_hex)?)?;
        if !after.agrees(&made.after) {
            return Err("the records or the admitted circuits are not the batch's".into());
        }
        c.env.keep_admissions(&settled.claims.proofs)?;
        let signature = self.key.sign(&cert_message(&digest_of(&settled.header))).to_bytes();
        let r = WalRecord::CommitteeHeaderSig { seq, header_bytes: header, signature };
        wal.append(&r).map_err(|e| e.to_string())?;
        self.said.apply(&r);
        // The state after the one header it signs at this number: no other can follow.
        self.known(wal, after)?;
        Ok(self.header_msg(seq).map(|m| send(from, m)).into_iter().collect())
    }

    /// What a batch takes from L1's queue is there, as this member sees L1 itself: a message of the queue has no signatures here. L1 settles no
    /// batch of another queue, but whoever goes by the committee's word does not wait for L1. The sequencer asks again when this member was behind.
    fn queued(&self, c: &Common, seq: u64, inbox: u64, public: &PublicPart) -> Result<(), String> {
        let l1 = c.l1.as_ref().ok_or("this member has not seen L1 yet")?;
        if l1.seq > seq {
            return Ok(());
        }
        for (index, e) in (inbox..).zip(public.entries()?) {
            let there = l1.pending_deposits.iter().find(|d| d.index == index).map(|d| d.to_entry()).transpose()?;
            if there != Some(e) {
                return Err(format!("entry {index} is not in L1's queue as this member sees it"));
            }
        }
        Ok(())
    }

    /// Know the state before batch `s.seq`, now and after a restart.
    fn known(&mut self, wal: &mut Wal, s: DeskState) -> Result<(), String> {
        if self.before.last_key_value().is_some_and(|b| *b.0 >= s.seq) {
            return Ok(());
        }
        let r = WalRecord::LedgerCheckpoint { seq: s.seq, inbox: s.ledger.inbox, inbox_chain: s.inbox_chain, ledger_snapshot: s.to_bytes() };
        wal.append(&r).map_err(|e| e.to_string())?;
        self.said.apply(&r);
        self.checkpoints += 1;
        if self.checkpoints >= CHECKPOINTS {
            wal.compact(&self.all_said()).map_err(|e| e.to_string())?;
            self.checkpoints = 0;
        }
        self.before.insert(s.seq, s);
        while self.before.len() > 4 {
            self.before.pop_first();
        }
        Ok(())
    }

    /// Everything this member said, as the log has it, and one checkpoint. No vote, release or signature is ever dropped.
    fn all_said(&self) -> Vec<WalRecord> {
        let s = &self.said;
        let mut all: Vec<WalRecord> = Vec::new();
        for ((seq, round, phase), (root, vote)) in &s.committee_votes {
            // The last stand of a number is the one that counts.
            all.push(WalRecord::CommitteeBallot {
                seq: *seq,
                round: *round,
                phase: *phase,
                batch_root: *root,
                stand: s.committee_stands[seq].clone(),
                vote_wire: vote.clone(),
            });
        }
        for (seq, (round, root, release)) in &s.committee_releases {
            let stand = s.committee_stands[seq].clone();
            all.push(WalRecord::CommitteeRelease { seq: *seq, round: *round, batch_root: *root, stand, release_wire: release.clone() });
        }
        all.extend(s.committee_header_sigs.iter().map(|(seq, (h, sig))| WalRecord::CommitteeHeaderSig { seq: *seq, header_bytes: *h, signature: *sig }));
        all.extend(s.latest_checkpoint.iter().map(|(seq, inbox, chain, state)| WalRecord::LedgerCheckpoint {
            seq: *seq,
            inbox: *inbox,
            inbox_chain: *chain,
            ledger_snapshot: state.clone(),
        }));
        all
    }

    fn strip(&mut self, c: &mut Common, wal: &mut Wal, msg: &WireMsg) -> Result<Effects, String> {
        let s = Strip::read(msg)?;
        if c.knows(s.header.seq) {
            return Ok(vec![]);
        }
        c.check_strip(&s)?;
        if let (false, Some(state)) = (self.before.contains_key(&(s.header.seq + 1)), &s.state) {
            let state = c.state_of(&s.header, state)?;
            self.known(wal, state)?;
        }
        c.follow(&s)?;
        Ok(vec![])
    }

    fn sample(c: &Common, to: PeerId, seq: u64, full: bool) -> Effects {
        let Some(s) = c.shelf.as_ref().and_then(|f| f.get(seq)) else { return vec![] };
        let has_state = matches!(to, PeerId::Committee(_) | PeerId::LightClient(_)) && full;
        vec![send(to, if has_state { s.to_msg(None) } else { s.sample(full) })]
    }

    pub(super) fn on_msg(&mut self, c: &mut Common, wal: &mut Wal, from: PeerId, msg: WireMsg) -> Result<Effects, String> {
        match msg {
            WireMsg::FetchTicketKey { lane_hex, ticket } => {
                let key = self.member.publish(&lane_of_hex(&lane_hex)?, ticket).map_err(why)?;
                Ok(vec![send(from, WireMsg::TicketKeyReply { member: self.member.index(), key_wire_hex: hex::encode(encode_ticket_key(&key)?) })])
            }
            WireMsg::ProposeBlind { lane_hex, batch_wire_hex, availability_wire_hex, valid_polka_hex } => {
                self.propose(c, wal, from, &lane_hex, &batch_wire_hex, &availability_wire_hex, valid_polka_hex.as_deref())
            }
            WireMsg::PolkaReached { polka_cert_hex } => self.polka(c, wal, from, &polka_cert_hex),
            WireMsg::RequestTicketRelease { batch_wire_hex, lock_cert_hex } => self.release(c, wal, from, &batch_wire_hex, &lock_cert_hex),
            WireMsg::CertifySettledBatch { at_seq, inbox, pre_state_hex, settled_wire_hex, sequencing, .. } => {
                self.certify(c, wal, from, at_seq, inbox, &pre_state_hex, &settled_wire_hex, &sequencing)
            }
            WireMsg::PublishDaStrip { .. } => self.strip(c, wal, &msg),
            WireMsg::SampleDa { seq, include_full_data } => Ok(Self::sample(c, from, seq, include_full_data)),
            WireMsg::FetchAdmission { floor_hex, circuit_hex } => c.admission(from, &floor_hex, &circuit_hex),
            WireMsg::AdmissionReply { statement_words, zolean_cert_hex } => {
                let last = self.before.last_key_value().map(|b| b.1.admitted.clone()).unwrap_or_default();
                let lacks = c.env.lacks(&last)?;
                if !lacks.is_empty() {
                    c.env.admit(&lacks, statement_words, unhex("a certificate", &zolean_cert_hex)?)?;
                }
                Ok(vec![])
            }
            WireMsg::DaSampleReply { .. } => Ok(vec![]),
            _ => Err("not a message for a member of the committee".into()),
        }
    }
}

#[cfg(all(test, feature = "litesvm-backend"))]
mod tests {
    use super::*;
    use crate::book::Entry;
    use crate::cli::{KeygenOptions, bootstrap_l1, generate_cluster_configs};
    use crate::config::{NetworkManifest, RoleConfig};
    use crate::core::{NodeCore, NodeIn, Role};
    use crate::l1::L1Adapter as _;
    use panzk_zkvm::solana_squared::{Deposit, solana_key};

    /// A member signs for no entry that it does not see in L1's queue itself: not one made up, not one changed, and none before it has seen L1.
    #[test]
    fn a_member_looks_the_queue_up_on_l1() {
        let built = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../dsig-v2/crates/solana-squared-sbf/target/deploy/solana_squared_sbf.so");
        let so = std::fs::read(std::env::var_os("SOLANA_SQUARED_SBF_SO").unwrap_or_else(|| built.into())).expect("solana_squared_sbf.so");
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions { max_seqs: 1, max_rounds: 1, ticket_bits: 0, ..KeygenOptions::new(dir.path().join("net")) }).unwrap();
        let m = NetworkManifest { genesis_pool: None, ..made.manifest };
        let l1 = bootstrap_l1(&m, &so, &made.keys_dir).unwrap();
        let cfg = RoleConfig { wal_dir: dir.path().join("wal"), ..RoleConfig::load(&made.committee[0]).unwrap() };
        let mut node = NodeCore::open(&cfg, &m).unwrap();
        let takes = |node: &NodeCore, seq: u64, inbox: u64, amounts: &[u64]| {
            let Role::Committee(seat) = &node.of else { unreachable!() };
            let entry = |n: &u64| hex::encode(Entry { of: Deposit::value(*n, solana_key(&[7; 32])), brings: vec![] }.to_bytes());
            seat.queued(&node.common, seq, inbox, &PublicPart { deposits: amounts.iter().map(entry).collect(), ..PublicPart::default() })
        };
        l1.deposit(5_000_000, &solana_key(&[7; 32]), None).unwrap();
        l1.deposit(6_000_000, &solana_key(&[7; 32]), None).unwrap();
        assert!(takes(&node, 0, 0, &[5_000_000]).is_err(), "it has not looked");
        node.handle(NodeIn::L1Observed(l1.observe_vault().unwrap())).unwrap();
        for (inbox, amounts, ok) in [(0, &[5_000_000, 6_000_000][..], true), (1, &[6_000_000], true), (1, &[5_000_000], false), (0, &[5_000_001], false), (2, &[1], false)] {
            assert_eq!(takes(&node, 0, inbox, amounts).is_ok(), ok, "{amounts:?} from {inbox} on");
        }
    }
}
