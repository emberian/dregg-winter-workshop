// SPDX-License-Identifier: AGPL-3.0-or-later
//! Servers that lie to a follower, one with the signatures of a quorum that is corrupt or gone. An honest server beside them is enough to have everything, and nothing stays on the disk that keeps the follower from it.

use std::io::Write as _;
use std::net::TcpListener;

use dsig_solana_wire::bridge_vault::members_root;
use ed25519_dalek::{Signer as _, SigningKey};

use super::*;
use crate::book::{DeskState, Env, PublicPart, assemble};
use crate::cli::{KeygenOptions, generate_cluster_configs};
use crate::config::load_ed25519_signing_key;
use crate::l1::BridgeHandoffWire;
use crate::terms::{next_entry, step_of};

/// A network's batches, two an epoch where committees hand over, each empty but for its slot.
struct World {
    m: NetworkManifest,
    keys: Vec<SigningKey>,
    batches: Vec<Batch>,
    steps: Vec<Step>,
    dir: tempfile::TempDir,
}

fn sign(keys: &[SigningKey], stakes: &[u64], message: &[u8], who: &[u32]) -> Certificate {
    Certificate {
        members: keys.iter().map(|k| k.verifying_key().to_bytes()).collect(),
        stakes: stakes.to_vec(),
        signatures: who.iter().map(|i| (*i, keys[*i as usize].sign(message).to_bytes())).collect(),
    }
}

impl World {
    fn new(producers: &[u64]) -> World {
        let dir = tempfile::tempdir().unwrap();
        let o = KeygenOptions {
            producers: producers.to_vec(), seats: 20, pool: false, tickets: 0, first_epoch: Some(2), max_seqs: 2, max_rounds: 1, ticket_bits: 1, provers: 0, ..KeygenOptions::new(dir.path().join("net"))
        };
        let made = generate_cluster_configs(&o).unwrap();
        let n = made.manifest.members.len();
        let keys = (0..n).map(|i| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap()).collect();
        World { m: made.manifest, keys, batches: vec![], steps: vec![], dir }
    }

    /// The batches at `slots`, signed by `who` of the committee, with the hand-overs between their epochs.
    fn history(&self, slots: &[u64], who: &[u32]) -> (Vec<Batch>, Vec<Step>) {
        let mut env = Env::new(&self.m, None, self.dir.path()).unwrap();
        let mut state = DeskState::genesis(&env, &self.m).unwrap();
        let (mut batches, mut steps, mut entry) = (vec![], vec![], self.m.handoff().unwrap());
        for slot in slots {
            let a = assemble(&mut env, &state, &PublicPart { slot: *slot, ..PublicPart::default() }, &[], false).unwrap();
            if a.header.epoch != entry.epoch {
                let next = next_entry(&entry, a.header.trail, entry.members_root);
                let signed = sign(&self.keys, &[], &next.to_bytes(), &[0, 1, 2]).signatures;
                steps.push(step_of(&entry, &next, &self.m.member_pubkeys().unwrap(), signed).unwrap());
                entry = next;
            }
            let cert = sign(&self.keys, &self.m.stakes(), &cert_message(&a.header.digest(&HostKeccak256)), who);
            batches.push(Batch { header: a.header, cert, data: a.data, availability: a.availability });
            state = a.after;
        }
        (batches, steps)
    }

    fn with(mut self, slots: &[u64], who: &[u32]) -> World {
        (self.batches, self.steps) = self.history(slots, who);
        self
    }

    fn entry(&self, epoch: u64) -> Handoff {
        epoch.checked_sub(1).map_or(self.m.handoff().unwrap(), |i| self.steps[i as usize].next)
    }

    /// The vault after the first `n` batches, with the digests of the last `kept` of them.
    fn vault(&self, n: usize, epoch: u64, kept: usize) -> L1VaultSnapshot {
        let last = &self.batches[n - 1].header;
        L1VaultSnapshot {
            slot: 1_000 + n as u64, vault_lamports: 0, rent_exempt_minimum: 0, roster: BridgeHandoffWire::from_handoff(&self.entry(epoch)),
            state: last.post_state.to_vec(), trail: last.leaves(&HostKeccak256), seq: n as u64,
            settled: self.batches[n - kept..n].iter().map(Batch::digest).collect(),
            deposits_total_count: 0, inbox: 0, inbox_chain: [0; 32], lease_slots: 100, last_ref: 0, force_slots: 0, log_seq: 0, genesis: 0, slot_len: 1, tip_hex: String::new(), density: 0, min_bond: 0, staked: 0,
            stakers: vec![], tables: vec![], stood: vec![], voters: vec![], certified: None, staker: [0; 32], table_root: [0; 32], bonded: 0, unbonding: 0, release_slot: 0, convicted: false,
            wind_slots: 0, window: 100, last_settled_slot: 0, last_inbox_progress_slot: 0, frozen: false, reclaimed: 0, escaped: 0, execution: [0; 32], dregg_supply: 0, finder_dregg: 0,
            pending_deposits: vec![],
        }
    }

    /// What a server has: each batch with the hand-overs that lead to it.
    fn shows(&self, batches: &[Batch], steps: &[Step]) -> BTreeMap<u64, Value> {
        let one = |b: &Batch| {
            let walk = &steps[..(b.header.epoch as usize).min(steps.len())];
            let v = Headed { walk, header: &b.header, cert: &b.cert, availability: &b.availability }.batch(&b.data, true).unwrap();
            (b.header.seq, v)
        };
        batches.iter().map(one).collect()
    }

    fn honest(&self) -> BTreeMap<u64, Value> {
        self.shows(&self.batches, &self.steps)
    }

    fn follower(&self, urls: &[String]) -> Shared {
        let f = Follower::open(&self.dir.path().join("follower"), self.m.clone(), urls).unwrap();
        Shared { f: Mutex::new(f), agent: ureq::AgentBuilder::new().timeout(Duration::from_secs(10)).build() }
    }
}

/// A server of these batches and of nothing else, at a port of its own.
fn server(has: BTreeMap<u64, Value>) -> String {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", listener.local_addr().unwrap());
    let has = Arc::new(has);
    std::thread::spawn(move || {
        for mut s in listener.incoming().flatten() {
            let has = has.clone();
            std::thread::spawn(move || {
                let (mut got, mut some) = (vec![], [0; 1 << 12]);
                while !got.windows(4).any(|w| w == b"\r\n\r\n") {
                    match s.read(&mut some) {
                        Ok(n) if n > 0 => got.extend_from_slice(&some[..n]),
                        _ => return,
                    }
                }
                let path = String::from_utf8_lossy(&got).split(' ').nth(1).unwrap_or("/").to_string();
                let v = path.strip_prefix("/light/batch/").and_then(|n| has.get(&n.parse().ok()?));
                let (status, body) = v.map_or((400, json!({ "error": "none here" })), |v| (200, json!({ "ok": v })));
                let body = body.to_string();
                let _ = write!(s, "HTTP/1.1 {status} X\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}", body.len());
            });
        }
    });
    url
}

impl Shared {
    /// Solana shows `l1`, and the follower looks for what is new as often as it takes for a lie to be found out.
    fn sees(&self, l1: &L1VaultSnapshot) -> u64 {
        for _ in 0..6 {
            self.lock().l1 = Some((l1.clone(), Instant::now()));
            if let Err(e) = self.catch_up() {
                println!("  {e}");
            }
        }
        let f = self.lock();
        f.sources.iter().for_each(|s| println!("  {}: gave wrong {}, {:?}", s.url, s.lied, s.trouble));
        f.at.next
    }
}

const ALL: [u32; 3] = [0, 1, 2];

/// Keys that a committee's members no longer need are taken after its epoch, and sign another committee into the next. A server gives a true batch by that hand-over. Nothing of it is taken, for
/// Solana has gone to other committees since, and the follower has all batches from the server beside it.
#[test]
fn a_hand_over_to_another_committee_is_not_taken_from_a_late_quorum() {
    let w = World::new(&[]).with(&[1, 2, 3, 4, 5, 6, 7, 8], &ALL);
    let theirs: Vec<SigningKey> = (0..4).map(|i| SigningKey::from_bytes(&[0x70 + i; 32])).collect();
    let root = members_root(&HostKeccak256, theirs.iter().map(|k| k.verifying_key().to_bytes()).collect::<Vec<_>>().as_flattened());
    let first = w.m.handoff().unwrap();
    let next = next_entry(&first, w.batches[2].header.trail, root);
    let step = step_of(&first, &next, &w.m.member_pubkeys().unwrap(), sign(&w.keys, &[], &next.to_bytes(), &ALL).signatures).unwrap();
    let forged = Batch { cert: sign(&theirs, &[], &cert_message(&w.batches[2].digest()), &ALL), ..w.batches[2].clone() };
    let mut lies = w.honest();
    lies.extend(w.shows(&[forged], std::slice::from_ref(&step)));
    // Of the rest it has the first two batches.
    lies.retain(|n, _| *n <= 2);

    let f = w.follower(&[server(lies), server(w.honest())]);
    assert_eq!(f.sees(&w.vault(8, 3, 1)), 8);
    let (f, l1) = (f.lock(), w.vault(8, 3, 1));
    assert!(f.steps.last().unwrap().next == l1.roster.to_handoff().unwrap() && f.sure == 3 && f.agreed == 8);
    assert!(f.sources[0].lied > 0 && f.sources[1].lied == 0);
    let kept = crate::terms::read_steps(&f.marks.get(STEPS).unwrap().unwrap()).unwrap();
    assert!(kept.iter().zip(&w.steps).all(|(a, b)| a.next == b.next) && kept.len() == 3);
}

/// The committee has certified a batch of the next epoch that Solana has not settled, and its members signed two hand-overs. The follower goes by the one that it hears first, and when Solana takes
/// the other it lets go of the first and of the batch that came with it, also when it was started again meanwhile.
#[test]
fn solana_decides_between_two_hand_overs() {
    let w = World::new(&[]).with(&[1, 2, 3, 4], &ALL);
    let theirs: Vec<SigningKey> = (0..4).map(|i| SigningKey::from_bytes(&[0x70 + i; 32])).collect();
    let root = members_root(&HostKeccak256, theirs.iter().map(|k| k.verifying_key().to_bytes()).collect::<Vec<_>>().as_flattened());
    let first = w.m.handoff().unwrap();
    let next = next_entry(&first, w.batches[2].header.trail, root);
    let step = step_of(&first, &next, &w.m.member_pubkeys().unwrap(), sign(&w.keys, &[], &next.to_bytes(), &ALL).signatures).unwrap();
    let forged = Batch { cert: sign(&theirs, &[], &cert_message(&w.batches[2].digest()), &ALL), ..w.batches[2].clone() };
    let mut lies = w.honest();
    lies.extend(w.shows(&[forged], std::slice::from_ref(&step)));
    lies.retain(|n, _| *n <= 2);
    let urls = [server(lies), server(w.honest())];

    let f = w.follower(&urls);
    // Solana is at the end of the first epoch, and knows of neither.
    assert_eq!(f.sees(&w.vault(2, 0, 1)), 3);
    assert!(f.lock().steps[0].next == next && f.lock().sure == 0);
    drop(f);
    let f = w.follower(&urls);
    assert_eq!(f.sees(&w.vault(4, 1, 1)), 4);
    let f = f.lock();
    assert!(f.steps[0].next == w.entry(1) && f.agreed == 4);
    assert!(f.kept(2).unwrap().cert == w.batches[2].cert, "the batch that came with the other hand-over is gone");
}

/// Five producers of seven, with a quarter of the stake, sign a history of their own, and Solana has no digest of batches so old. The follower takes none of it, and has everything from the honest
/// server. A batch that no such stake signed is taken where Solana shows that it is the settled one.
#[test]
fn a_follower_takes_no_history_of_a_small_part_of_the_stake() {
    let w = World::new(&[70, 5, 5, 5, 5, 5, 5]).with(&[1, 2, 3, 4], &[0]);
    let (other, _) = w.history(&[5, 6], &[2, 3, 4, 5, 6]);
    assert!(other[0].header != w.batches[0].header);
    let lies = w.shows(&other, &[]);

    let alone = w.follower(&[server(lies.clone())]);
    assert_eq!(alone.sees(&w.vault(4, 0, 1)), 0);
    assert!(alone.lock().behind().unwrap().contains("two thirds of the stake"));
    assert!(alone.lock().batches.get("0").unwrap().is_none());
    drop(alone);
    let f = w.follower(&[server(lies), server(w.honest())]);
    assert_eq!(f.sees(&w.vault(4, 0, 1)), 4);
    assert!(f.lock().agreed == 4 && f.lock().sources[1].lied == 0);

    let bare = Batch { cert: sign(&w.keys, &w.m.stakes(), b"nothing", &[]), ..w.batches[0].clone() };
    for (settled, takes) in [(2, 0), (1, 1)] {
        let dir = tempfile::tempdir().unwrap();
        let there = World { dir, m: w.m.clone(), keys: vec![], batches: vec![], steps: vec![] };
        let g = there.follower(&[server(w.shows(std::slice::from_ref(&bare), &[]))]);
        assert_eq!(g.sees(&w.vault(settled, 0, 1)), takes);
    }
}

/// A corrupt quorum signs two histories, and a server gives the beginning of the one that Solana did not settle. The honest server's next batch goes on from another, so the follower asks for all again
/// that Solana was not seen to have, and ends with what Solana has.
#[test]
fn a_follower_comes_back_from_a_history_that_a_corrupt_quorum_signed() {
    let w = World::new(&[]).with(&[1, 2, 3, 4], &ALL);
    let (other, _) = w.history(&[5], &ALL);
    let f = w.follower(&[server(w.shows(&other, &[])), server(w.honest())]);
    assert_eq!(f.sees(&w.vault(4, 1, 1)), 4);
    let f = f.lock();
    assert!(f.agreed == 4 && f.sources[0].lied > 0 && f.sources[1].lied == 0 && f.at.ledger.commitment() == w.batches[3].header.post_state);
}

/// The same where the server that lies has only the second batch of its history. The honest one gave the first, so it is the honest one that seems to have given another history, each time that the
/// follower begins again with the other.
#[test]
fn a_server_that_breaks_in_later_keeps_the_follower_from_nothing() {
    let w = World::new(&[]).with(&[1, 2, 3, 4], &ALL);
    let (other, _) = w.history(&[5, 6], &ALL);
    for order in [[0, 1], [1, 0]] {
        let dir = tempfile::tempdir().unwrap();
        let there = World { dir, m: w.m.clone(), keys: vec![], batches: vec![], steps: vec![] };
        let urls = [server(w.shows(&other[1..], &[])), server(w.honest())];
        let f = there.follower(&order.map(|i| urls[i].clone()));
        assert_eq!(f.sees(&w.vault(4, 1, 1)), 4);
        assert_eq!(f.lock().at.ledger.commitment(), w.batches[3].header.post_state);
    }
}
