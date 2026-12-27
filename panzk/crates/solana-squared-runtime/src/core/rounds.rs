// SPDX-License-Identifier: AGPL-3.0-or-later
//! The first epoch's round keys ([`panzk_zkvm::solana_squared::round_layer`]) as the node has them: who made them, where they lie, and what a precommit carries by them.
//!
//! The manifest has each member's signed root of its round seeds. Beside a member's master key is a file with the pads that the other members' seeds yield for it. By both a member seals its keys of a
//! batch's tickets into its precommit of a round, and `n - f` precommits of that one round open them all (Lean `RoundKeyLayer.lock_opens_with_no_message`).
//!
//! The layer never replaces the question that a lock puts to the members: that goes out as before, since by it they also erase the number's keys. So whatever a precommit lacks, a layer that is
//! missing, spoiled or of an epoch without round keys, comes with the members' answers.
//!
//! Only for members of equal weight. A layer opens by the count of its round's seeds, and a lock is by stake: with unequal stakes `n - f` precommits may be no lock, and what they open may be
//! of a batch that loses.
use std::{collections::BTreeMap, path::Path, sync::Arc};

use dsig_solana_wire::bridge_vault::Handoff;
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::{
    blind_seq::{Ballot, BlindBatch, Certificate, Committee, Phase},
    operator::signed_by,
    round_layer::{Binding, RoundBook, RoundKeys, RoundLayer, RoundSeeds, RoundSetup, open_round_layers},
};
use pqtr_sched::TicketRelease;
use crate::slots::{SlotKeys, decode_slot_keys};
use panzk_zkvm::solana_squared::slot_encrypt::{Release, Secret, blind::{SLOT_COVER, slot_layer}};
use zeroize::{Zeroize, Zeroizing};

use crate::config::{NetworkManifest, load_secret_32, write_private};
use crate::durable::forget;
use crate::handover::forget_generation;
use crate::wal::ReplayState;

/// The longest layer that a member seals and a sequencer keeps.
pub(crate) use solana_squared_wire::wire::MOST_ROUND_BYTES as MOST;

fn setup(h: &Handoff, stakes: &[u64], seqs: u64, rounds: u8) -> Option<Arc<RoundSetup>> {
    let (n, f) = (h.committee_size as usize, h.fault_bound as usize);
    if stakes.windows(2).any(|w| w[0] != w[1]) {
        return None;
    }
    let r = RoundSetup::new(h.instance, h.epoch, n, f, 0, seqs.try_into().ok()?, rounds.into())?;
    // Bound the per-seat allocation even for a manifest read from disk.
    (n >= 4 && r.threshold() == h.quorum as usize && u64::from(r.count()) * n as u64 <= 1 << 20).then(|| Arc::new(r))
}

fn registration(h: &Handoff, r: &RoundSetup, seat: u32, root: &[u8; 32]) -> Vec<u8> {
    [b"SSQSEED1".as_slice(), &h.members_root, &r.id, &seat.to_le_bytes(), root].concat()
}

/// Every member's seeds and what each grants the others, for whoever makes all the keys. The public part for the manifest; `None` for a committee that takes no layers.
pub(crate) fn provision(dir: &Path, h: &Handoff, stakes: &[u64], seqs: u64, rounds: u8, members: &[(SigningKey, [u8; 32])]) -> Result<Option<String>, String> {
    let Some(r) = setup(h, stakes, seqs, rounds) else { return Ok(None) };
    let seeds: Vec<_> = members.iter().enumerate().map(|(i, m)| RoundSeeds::generate(r.clone(), i as u32, &m.1)).collect();
    let mut public = r.id.to_vec();
    for (s, (key, _)) in seeds.iter().zip(members) {
        public.extend(s.root());
        public.extend(key.sign(&registration(h, &r, s.seat, &s.root())).to_bytes());
        let mut private = Zeroizing::new(Vec::with_capacity(32 + (r.n - 1) * r.count() as usize * 32));
        private.extend(r.id);
        for holder in seeds.iter().filter(|x| x.seat != s.seat) {
            let mut grant = holder.grant(s.seat);
            private.extend(grant.iter().flatten().flat_map(|v| v.to_le_bytes()));
            grant.as_flattened_mut().zeroize();
        }
        write_private(&dir.join(format!("committee-{}.master.key.rounds", s.seat)), &private)?;
    }
    Ok(Some(hex::encode(public)))
}

pub(super) fn load(m: &NetworkManifest) -> Result<Option<Arc<RoundKeys>>, String> {
    let Some(public) = m.round_keys_hex.as_ref().filter(|_| m.producers.is_none()) else { return Ok(None) };
    let (h, members) = (m.handoff()?, m.member_pubkeys()?);
    let r = setup(&h, &m.stakes(), m.shares().start(1), m.max_rounds).ok_or("round keys for a committee that takes none")?;
    let raw = hex::decode(public).map_err(|e| format!("round_keys_hex: {e}"))?;
    if raw.len() != 32 + 96 * r.n || !raw.starts_with(&r.id) || members.len() != r.n {
        return Err("round_keys_hex is of another committee or other rounds".into());
    }
    let mut roots = BTreeMap::new();
    for (i, b) in (0u32..).zip(raw[32..].chunks_exact(96)) {
        let root = b[..32].try_into().expect("one root");
        if !signed_by(&members[i as usize], &registration(&h, &r, i, &root), b[32..].try_into().expect("one signature")) {
            return Err(format!("round_keys_hex: member {i} has not signed its root"));
        }
        roots.insert(i, root);
    }
    Ok(Some(Arc::new(RoundKeys { setup: r, roots })))
}

/// The round keys of member `seat`, whose master key is at `path`. `over`: the epoch has ended for it, and it has none.
///
/// The grants are erased before the master key ([`forget_generation`]), so a stop on the way leaves the master key alone. Where the epoch is over both are gone after this. In an epoch that runs, a
/// master key without its grants is no hand-over but a file that was lost or never came: an error, which the member says to its operator, and goes on with bare precommits.
pub(super) fn book(keys: &Arc<RoundKeys>, path: &Path, seat: u32, over: bool) -> Result<Option<RoundBook>, String> {
    let p = path.with_added_extension("rounds");
    let has = |f: &Path| f.try_exists().map_err(|e| format!("{}: {e}", f.display()));
    if over {
        if has(path)? {
            forget_generation(path).map_err(|e| format!("{}: {e}", path.display()))?;
        }
        if has(&p)? {
            forget(&p).map_err(|e| format!("{}: {e}", p.display()))?;
        }
        return Ok(None);
    }
    match (has(path)?, has(&p)?) {
        (true, true) => {}
        (false, _) => return Ok(None),
        (true, false) => return Err(format!("{}: this member's round grants are not there, and its first epoch runs. They go wherever its master key goes", p.display())),
    }
    let master = Zeroizing::new(load_secret_32(path)?);
    let seeds = RoundSeeds::generate(keys.setup.clone(), seat, &master);
    let bytes = Zeroizing::new(std::fs::read(&p).map_err(|e| format!("{}: {e}", p.display()))?);
    let size = keys.setup.count() as usize * 32;
    if keys.roots.get(&seat) != Some(&seeds.root()) || bytes.len() != 32 + (keys.setup.n - 1) * size || !bytes.starts_with(&keys.setup.id) {
        return Err(format!("{}: not of this member's round keys", p.display()));
    }
    let mut book = RoundBook::new(keys.clone(), seeds);
    let others = (0..keys.setup.n as u32).filter(|i| *i != seat);
    for (holder, raw) in others.zip(bytes[32..].chunks_exact(size)) {
        book.receive(holder, raw.as_chunks::<32>().0.iter().map(|b| std::array::from_fn(|i| u16::from_le_bytes([b[i * 2], b[i * 2 + 1]]))).collect());
    }
    Ok(Some(book))
}

/// Take from a book that was just made what the log says is spent: every number that is over or locked, and of the others each round that has this member's precommit. A round that failed takes no
/// other round of its number with it.
pub(super) fn spend(book: &mut RoundBook, said: &ReplayState) {
    let first = book.keys.setup.first_seq;
    (first..said.committee_floor.0.min(first + u64::from(book.keys.setup.seqs))).for_each(|seq| book.erase_seq(seq));
    said.committee_releases.keys().for_each(|seq| book.erase_seq(*seq));
    let voted = said.committee_votes.keys().filter(|v| v.2 == Phase::Precommit).map(|v| (v.0, v.1));
    voted.chain(said.round_releases.keys().copied()).for_each(|(seq, round)| book.erase_round(seq, round));
}

#[cfg(test)]
fn seal(book: &mut RoundBook, b: &Ballot, payload: &[u8]) -> Option<Vec<u8>> {
    seal_cover(book, b, payload, None)
}

pub(super) fn seal_cover(book: &mut RoundBook, b: &Ballot, payload: &[u8], slots: Option<(&BlindBatch, &[Secret])>) -> Option<Vec<u8>> {
    let r = &book.keys.setup;
    if b.phase != Phase::Precommit || (b.lane.instance, b.lane.epoch) != (r.instance, r.epoch) {
        return None;
    }
    let bind = Binding { seq: b.lane.seq, round: b.lane.round, batch: b.batch, seat: book.seeds.seat };
    let wire = match slots {
        Some((batch, secrets)) if !secrets.is_empty() => slot_layer(book, &bind, batch, payload, secrets),
        _ => book.layer(&bind, payload),
    }?.to_bytes();
    (wire.len() <= MOST).then_some(wire)
}

/// The layers of the precommits that came, by number, round and seat: a round of one number says nothing of the same round of another.
#[derive(Default)]
pub(super) struct Layers(BTreeMap<(u64, u64, u32), RoundLayer>);

impl Layers {
    /// Keep what `seat`'s precommit `b` carried, if its seed is the seat's of that number and round. The first one counts: a member on the rules makes one.
    pub(super) fn take(&mut self, keys: &RoundKeys, b: &Ballot, seat: u32, wire: &[u8]) {
        let r = &keys.setup;
        let at = (b.lane.seq, b.lane.round, seat);
        if b.phase != Phase::Precommit || (b.lane.instance, b.lane.epoch) != (r.instance, r.epoch) || wire.len() > MOST || self.0.contains_key(&at) {
            return;
        }
        if let Some(layer) = RoundLayer::from_bytes(wire, r.n).filter(|l| keys.seed_ok(seat, at.0, at.1, &l.opening)) {
            self.0.insert(at, layer);
        }
    }

    /// Nothing below number `seq` is opened any more.
    pub(super) fn forget_below(&mut self, seq: u64) {
        self.0 = self.0.split_off(&(seq, 0, 0));
    }

    /// What the precommits in `lock`, which the caller has checked and has in its log, carried: by seat, `None` for a signer whose layer is not here or does not open. Nobody else's layer counts.
    pub(super) fn open(&self, keys: &RoundKeys, lock: &Certificate) -> Vec<(u32, Option<Vec<u8>>)> {
        let b = lock.ballot;
        if b.phase != Phase::Precommit || (b.lane.instance, b.lane.epoch) != (keys.setup.instance, keys.setup.epoch) {
            return vec![];
        }
        let seats = lock.votes.iter().map(|v| v.0.member);
        let layers: Vec<_> = seats.clone().filter_map(|m| Some((m, self.0.get(&(b.lane.seq, b.lane.round, m))?))).collect();
        let mut opened = open_round_layers(keys, b.lane.seq, b.lane.round, &b.batch, &layers);
        seats.map(|m| (m, opened.remove(&m).and_then(|o| Some(o.ok()?.payload)))).collect()
    }

    /// Check each opening against the locked batch and the signer's
    /// actual seats. A missing or malformed cover leaves the normal
    /// answer to the lock available, also for a mixed batch.
    pub(super) fn releases(&self, keys: &RoundKeys, com: &Committee, slots: Option<&SlotKeys>, batch: &BlindBatch, lock: &Certificate)
        -> (Vec<TicketRelease>, Vec<Release>) {
        let mut tickets = vec![];
        let mut given = vec![];
        if lock.ballot.batch != batch.root() || lock.ballot.lane.seq != batch.lane.seq {
            return (tickets, given);
        }
        for (member, payload) in self.open(keys, lock) {
            let Some(bytes) = payload else { continue };
            let ticket = if let Some(b) = bytes.strip_prefix(SLOT_COVER) {
                let mut r = crate::wire::BinReader::new(b);
                let Some(ticket) = r.slice(MOST) else { continue };
                if let (Some(s), Some(all)) = (slots, decode_slot_keys(r.0)) {
                    given.extend(all.into_iter().filter(|k| s.seating.holder(k.1.member as u32) == Some(member)
                        && s.release_ok(batch, k)).map(|k| k.1));
                }
                ticket
            } else { &bytes[..] };
            if !ticket.is_empty() && let Some(t) = crate::wire::decode_ticket_release(ticket)
                && t.member == member && com.release_ok(batch, &t) {
                tickets.push(t);
            }
        }
        (tickets, given)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::wire::{encode_vote, vote_and_layer, with_layer};
    use panzk_zkvm::solana_squared::{blind_seq::Member, operator::roster_root};

    struct Four {
        h: Handoff,
        c: Committee,
        voters: Vec<Member>,
        ids: Vec<SigningKey>,
        keys: Arc<RoundKeys>,
        books: Vec<RoundBook>,
    }

    impl Four {
        fn ballot(&self, seq: u64, round: u64) -> Ballot {
            Ballot { lane: self.c.round(seq, round), phase: Phase::Precommit, batch: [(16 * seq + round) as u8 + 1; 50] }
        }

        /// The lock by the first three, and their votes.
        fn lock(&self, b: Ballot) -> Certificate {
            let votes: Vec<_> = self.voters[..3].iter().map(|v| v.sign(&[b]).pop().unwrap()).collect();
            Certificate::gather(&self.c, b, &votes).unwrap()
        }
    }

    fn four() -> Four {
        let ids: Vec<_> = (1..=4).map(|i| SigningKey::from_bytes(&[i; 32])).collect();
        let members: Vec<_> = ids.iter().map(|k| k.verifying_key().to_bytes()).collect();
        let h = Handoff { instance: [7; 32], epoch: 0, prev_entry: [0; 32], prev_closing_batch: [0; 32],
            members_root: roster_root(&members, &[]), committee_size: 4, fault_bound: 1, quorum: 3 };
        let voters: Vec<_> = (0..4).map(|i| Member::new(&h, i, &[i as u8 + 20; 32], 0..2, 2, 1).unwrap()).collect();
        let registered: Vec<_> = voters.iter().zip(&ids).map(|(v, k)| v.register(&h, |b| k.sign(b).to_bytes())).collect();
        let c = Committee::new(h, &members, 1, &registered).unwrap();
        let setup = setup(&h, &[], 256, 4).unwrap();
        let seeds: Vec<_> = (0..4).map(|i| RoundSeeds::generate(setup.clone(), i, &[i as u8 + 42; 32])).collect();
        let keys = Arc::new(RoundKeys { setup, roots: seeds.iter().map(|s| (s.seat, s.root())).collect() });
        let grants: Vec<Vec<_>> = (0..4).map(|dealer| seeds.iter().map(|s| (s.seat, s.grant(dealer))).collect()).collect();
        let books: Vec<_> = seeds.into_iter().zip(grants).map(|(s, grants)| {
            let mut b = RoundBook::new(keys.clone(), s);
            for (holder, grant) in grants { b.receive(holder, grant) }
            b
        }).collect();
        Four { h, c, voters, ids, keys, books }
    }

    #[test]
    fn only_the_locked_round_supplies_precommit_layers() {
        let mut t = four();
        let (lost, b) = (t.ballot(0, 0), t.ballot(0, 1));
        let lock = t.lock(b);
        let mut layers = Layers::default();
        // Two of a round that failed: not enough of it, and nothing of another round.
        for i in 0..2 {
            let of_lost = seal(&mut t.books[i], &lost, &[0xff]).unwrap();
            layers.take(&t.keys, &lost, i as u32, &of_lost);
            layers.take(&t.keys, &b, i as u32, &of_lost);
        }
        for i in 0..3 {
            assert!(layers.open(&t.keys, &lock).iter().all(|o| o.1.is_none()));
            let layer = seal(&mut t.books[i], &b, &[i as u8]).unwrap();
            // 425 bytes for the seed with its path and for the shares, and 52 around the payload.
            assert_eq!(layer.len() - 1, 425 + 52);
            assert!(seal(&mut t.books[i], &b, &[9]).is_none());
            let vote = t.voters[i].sign(&[b]).pop().unwrap();
            let packet = with_layer(&encode_vote(&vote), &layer);
            let (vote, part) = vote_and_layer(&packet).unwrap();
            layers.take(&t.keys, &vote.ballot, vote.signed.member, part.unwrap());
        }
        assert_eq!(layers.open(&t.keys, &lock), vec![(0, Some(vec![0])), (1, Some(vec![1])), (2, Some(vec![2]))]);
        let mut wrong = lock.clone();
        wrong.ballot.batch[0] ^= 1;
        assert!(layers.open(&t.keys, &wrong).iter().all(|o| o.1.is_none()));
    }

    /// Round zero of one number and round zero of the next, by the same three seats: both open, and a number that is over takes its layers with it.
    #[test]
    fn the_same_round_of_the_next_number_opens_too() {
        let mut t = four();
        let mut layers = Layers::default();
        let mut locks = vec![];
        for seq in 0..2 {
            let b = t.ballot(seq, 0);
            for i in 0..3 {
                let layer = seal(&mut t.books[i], &b, &[seq as u8, i as u8]).unwrap();
                layers.take(&t.keys, &b, i as u32, &layer);
            }
            locks.push(t.lock(b));
        }
        for (seq, lock) in locks.iter().enumerate() {
            let all: Vec<_> = (0..3u8).map(|i| (u32::from(i), Some(vec![seq as u8, i]))).collect();
            assert_eq!(layers.open(&t.keys, lock), all, "number {seq}");
        }
        layers.forget_below(1);
        assert_eq!(layers.0.len(), 3);
        assert!(layers.open(&t.keys, &locks[0]).iter().all(|o| o.1.is_none()) && layers.open(&t.keys, &locks[1]).iter().all(|o| o.1.is_some()));
    }

    /// A signer whose layer is missing, spoiled or of another batch is named as one that has still to answer, and a layer of a seat that is not in the lock is not in what opens.
    #[test]
    fn a_signer_without_a_good_layer_is_still_to_be_asked() {
        let mut t = four();
        let b = t.ballot(0, 0);
        let lock = t.lock(b);
        let wires: Vec<_> = (0..4).map(|i| seal(&mut t.books[i], &b, &[i as u8]).unwrap()).collect();
        let with = |of: &[(usize, Vec<u8>)]| {
            let mut l = Layers::default();
            of.iter().for_each(|(i, w)| l.take(&t.keys, &b, *i as u32, w));
            l.open(&t.keys, &lock).into_iter().map(|o| o.1.is_some()).collect::<Vec<_>>()
        };
        let good = |i: usize| (i, wires[i].clone());
        assert_eq!(with(&[good(0), good(1), good(2)]), [true; 3]);
        // The fourth seat did not sign this lock: with two signers' seeds there are too few.
        assert_eq!(with(&[good(0), good(1), good(3)]), [false; 3]);
        let mut spoiled = wires[2].clone();
        *spoiled.last_mut().unwrap() ^= 1;
        assert_eq!(with(&[good(0), good(1), (2, spoiled)]), [true, true, false]);
        // Another seat's layer, and bytes that are none.
        assert_eq!(with(&[good(0), good(1), (2, wires[1].clone())]), [false; 3]);
        assert_eq!(with(&[good(0), good(1), (2, vec![7; 40])]), [false; 3]);
    }

    /// A member that starts again has what its log leaves it: not the round that failed, and still the next round of that number.
    #[test]
    fn a_failed_round_is_spent_after_a_restart_and_the_next_is_not() {
        let mut t = four();
        let mut said = ReplayState::default();
        said.round_releases.insert((0, 0), ([1; 50], vec![]));
        let at = |seq, round| t.ballot(seq, round);
        let [failed, next, over, later] = [at(0, 0), at(0, 1), at(1, 1), at(2, 0)];
        let book = &mut t.books[0];
        spend(book, &said);
        assert!(seal(book, &failed, &[1]).is_none());
        assert!(seal(book, &next, &[1]).is_some());
        said.committee_floor.0 = 2;
        spend(book, &said);
        assert!(seal(book, &over, &[1]).is_none());
        assert!(seal(book, &later, &[1]).is_some());
    }

    /// Unequal stakes take no layers, and of the two files of an epoch neither is ever missing in silence.
    #[test]
    fn half_erased_round_keys_are_finished_or_said() {
        let t = four();
        let dir = tempfile::tempdir().unwrap();
        let members: Vec<_> = t.ids.iter().zip(0u8..).map(|(k, i)| (k.clone(), [i + 42; 32])).collect();
        assert_eq!(provision(dir.path(), &t.h, &[1, 1, 1, 2], 256, 4, &members).unwrap(), None);
        assert!(provision(dir.path(), &t.h, &[5; 4], 256, 4, &members).unwrap().is_some());
        let (master, grants) = (dir.path().join("committee-0.master.key"), dir.path().join("committee-0.master.key.rounds"));
        let there = || (master.exists(), grants.exists());
        assert!(book(&t.keys, &master, 0, false).unwrap().is_none());
        crate::config::write_secret_0600(&master, &members[0].1).unwrap();
        assert!(book(&t.keys, &master, 0, false).unwrap().is_some());
        // A stop between the two erasures.
        forget(&grants).unwrap();
        assert!(book(&t.keys, &master, 0, false).is_err_and(|e| e.contains("round grants are not there")));
        assert_eq!(there(), (true, false));
        assert!(book(&t.keys, &master, 0, true).unwrap().is_none());
        assert_eq!(there(), (false, false));
        assert!(provision(dir.path(), &t.h, &[], 256, 4, &members).unwrap().is_some());
        assert!(book(&t.keys, &master, 0, true).unwrap().is_none());
        assert_eq!(there(), (false, false));
    }
}
