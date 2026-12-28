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
            deposits_total_count: 0, inbox: 0, inbox_chain: [0; 32], lease_slots: 100, last_ref: 0, force_slots: 0, final_slot: 0, final_total: 0, vault_epoch: 0, log_seq: 0, genesis: 0, slot_len: 1, tip_hex: String::new(), density: 0, min_bond: 0, staked: 0,
            stakers: vec![], tables: vec![], stood: vec![], voters: vec![], certified: None, staker: [0; 32], table_root: [0; 32], bonded: 0, unbonding: 0, release_slot: 0, convicted: false,
            wind_slots: 0, window: 100, allow_forced_public_tx: false, last_settled_slot: 0, last_inbox_progress_slot: 0, frozen: false, reclaimed: 0, escaped: 0, execution: [0; 32], dregg_supply: 0, finder_dregg: 0,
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

/// Where producers vote, three of five with 75 of 100 of the stake have certified two batches that Solana has not settled. The follower has them. Then all of the network's machines are gone at once, and
/// the vault freezes one batch behind the follower, or in the last one that it has: it stands at the state that the vault froze in, and what it shows of an account opens there. It does so too when it
/// starts again.
#[test]
fn a_follower_of_producers_has_what_solana_settles_last() {
    for last in [3, 4] {
        let w = World::new(&[30, 25, 20, 15, 10]).with(&[1, 2, 3, 4], &[0, 1, 2]);
        let f = w.follower(&[server(w.honest())]);
        assert_eq!(f.sees(&w.vault(2, 0, 2)), 4);
        assert!(f.lock().agreed == 2 && f.lock().behind().is_none());
        assert!(!f.alone());
        f.lock().sources.iter_mut().for_each(|s| s.url = "http://127.0.0.1:9".into());
        f.go_on();
        assert!(f.alone(), "it asks Solana sooner now");
        let frozen = L1VaultSnapshot { frozen: true, ..w.vault(last, 0, 1) };
        let whole = |f: &Shared| {
            assert_eq!(f.sees(&frozen), last as u64);
            assert!(!f.alone(), "the vault has come to its end");
            let f = f.lock();
            assert!(f.agreed == last as u64 && f.behind().is_none() && f.at.ledger.commitment()[..] == frozen.state[..]);
            // As `escape` opens it.
            let key = *f.at.ledger.accounts().find(|(_, a)| a.as_vk().is_some()).expect("an account of the beginning").0;
            let opening = hex::decode(f.account(&key).unwrap()["escape"]["self"].as_str().unwrap()).unwrap();
            let record = dsig_solana_wire::wind_out::account(&frozen.state, frozen.inbox, &mut dsig_solana_wire::claim_run::Reader(&opening[1..]));
            assert!(record.is_ok_and(|r| r[0] == key));
        };
        whole(&f);
        drop(f);
        whole(&w.follower(&["http://127.0.0.1:9".into()]));
    }
}

/// What producers with two thirds of the stake or less signed is no certificate: nothing beyond Solana is taken by it. And where a stake that could signed two batches, the one that Solana did not
/// settle is let go of, also when the vault freezes right after the other.
#[test]
fn a_follower_of_producers_goes_beyond_solana_by_the_stake_alone() {
    for (stakes, who, takes) in [(&[20, 20, 10, 10], &[0, 1][..], 2), (&[20, 20, 10, 10], &[0, 1, 2], 4), (&[30, 25, 25, 20], &[0, 1], 2)] {
        let w = World::new(stakes).with(&[1, 2, 3, 4], who);
        let f = w.follower(&[server(w.honest())]);
        assert_eq!(f.sees(&w.vault(2, 0, 2)), takes, "{stakes:?}, signed by {who:?}");
        assert!(f.lock().behind().is_none());
    }
    let w = World::new(&[30, 25, 20, 15, 10]).with(&[1, 2, 3], &ALL);
    let (other, _) = w.history(&[1, 2, 7, 8], &ALL);
    assert!(other[1].header == w.batches[1].header && other[2].header != w.batches[2].header);
    let f = w.follower(&[server(w.shows(&other, &[]))]);
    assert_eq!(f.sees(&w.vault(2, 0, 2)), 4);
    f.lock().sources[0].url = server(w.honest());
    assert_eq!(f.sees(&L1VaultSnapshot { frozen: true, ..w.vault(3, 0, 1) }), 3);
    assert_eq!(f.lock().at.ledger.commitment(), w.batches[2].header.post_state);
}

/// A wallet can fetch the very file the follower would leave if nothing else settled.
/// Neither a certified tail, an old answer from Solana, nor missing notes may be offered as that file.
fn live_exit_file(w: &World, n: usize, lost_history: bool) {
    let dir = tempfile::tempdir().unwrap();
    let follower = Follower::open(dir.path(), w.m.clone(), &[server(w.honest())]).unwrap();
    let f = Arc::new(Shared { f: Mutex::new(follower), agent: ureq::Agent::new() });
    let rt = tokio::runtime::Builder::new_multi_thread().worker_threads(2).enable_all().build().unwrap();
    let listener = rt.block_on(tokio::net::TcpListener::bind("127.0.0.1:0")).unwrap();
    let url = format!("http://{}/exit.ssq", listener.local_addr().unwrap());
    let answering = f.clone();
    rt.spawn(crate::front::listen(listener, 4, move |_, req| answering.clone().serve(req)));
    let get = || ureq::get(&url).timeout(Duration::from_secs(10)).call();
    let unavailable = || assert_eq!(get().unwrap_err().into_response().unwrap().status(), 503);
    unavailable(); // Solana has not answered yet.
    let vault = w.vault(n, 0, 1);
    let tip = w.batches.len() as u64;
    assert_eq!(f.sees(&vault), tip);
    f.lock().l1.as_mut().unwrap().1 -= SILENT;
    unavailable();
    f.lock().l1 = Some((vault.clone(), Instant::now()));
    f.lock().l1.as_mut().unwrap().0.state[0] ^= 1;
    unavailable(); // Same sequence, different state.
    f.lock().l1 = Some((vault.clone(), Instant::now()));
    if lost_history {
        // The settled point has dropped out of the history. It must come from the kept batches.
        assert!(tip > n as u64);
        f.lock().notes = Kept::default();
    } else if tip == n as u64 {
        let notes = std::mem::take(&mut f.lock().notes);
        unavailable();
        // A structurally valid checkpoint with a different first leaf
        // cannot authenticate against the settled notes account.
        let mut wrong = notes.to_bytes();
        let original = notes.told(tip, [0; 3]).unwrap();
        assert_eq!(hex::encode(&wrong[4..36]), original.leaves[0]);
        wrong[4] ^= 1;
        let altered = Kept::from_bytes(&wrong).unwrap();
        assert_ne!(altered.told(tip, [0; 3]).unwrap().leaves, original.leaves);
        f.lock().notes = altered;
        unavailable();
        f.lock().notes = notes;
    }

    let r = get().unwrap();
    assert_eq!(r.header("content-type"), Some("application/octet-stream"));
    assert_eq!(r.header("cache-control"), Some("no-store"));
    assert_eq!(r.header("access-control-allow-origin"), Some("*"));
    let mut bytes = Vec::new();
    r.into_reader().read_to_end(&mut bytes).unwrap();
    let path = f.lock().dir.join(crate::exit_file::NAME);
    assert!(!path.exists());
    assert!(bytes.starts_with(crate::exit_file::MAGIC));
    let word = |i: usize| u64::from_le_bytes(bytes[i..i + 8].try_into().unwrap());
    assert_eq!(word(8), n as u64);
    let end = 24 + word(16) as usize;
    assert_eq!(Ledger::from_snapshot_bytes(&bytes[24..end]).unwrap().commitment()[..], vault.state[..]);
    let told: Told = serde_json::from_slice(&bytes[end + 8..]).unwrap();
    assert_eq!(told.seq, n as u64);
    assert!(!told.leaves.is_empty());
    assert_eq!(f.lock().at.next, tip, "a download must not rewind the certified ledger");
    assert_eq!(f.sees(&L1VaultSnapshot { frozen: true, ..vault }), n as u64);
    assert_eq!(bytes, std::fs::read(path).unwrap());
}

/// The servers give batches and never the history of the private notes, as when each question for it came too late. The follower makes the history after every batch of what the batches published, so
/// whoever has notes finds them, unspent and opened to the ledger that the vault froze in, whichever batch that was the state after.
#[test]
fn private_notes_are_found_after_whichever_batch_the_vault_froze() {
    use crate::book::{Draft, Entry};
    use crate::note_history::{History, Keys};
    use dsig_realcrypto::mlkem_diversified::Wallet;

    let dir = tempfile::tempdir().unwrap();
    let made = generate_cluster_configs(&KeygenOptions {
        producers: vec![30, 25, 20, 15, 10], seats: 20, tickets: 0, ticket_bits: 1, max_rounds: 1, execution: crate::config::L1ExecutionKind::in_room("open"),
        ..KeygenOptions::new(dir.path().join("net"))
    }).unwrap();
    let m = made.manifest;
    let keys: Vec<_> = (0..5).map(|i| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap()).collect();
    let pool = PoolEnv::of(&m).unwrap().unwrap();
    let (sk, view) = ([31; 32], [41; 32]);
    let wallet = Wallet::from_seed(&view, &dreggference_wire::pool5::pool5_pk_prf(&sk));
    let to = hex::encode(wallet.address(&wallet.index(&[1; 8])).0);
    // The batches at these slots, and whether each pays the owner a note of lamports.
    let history = |of: &[(u64, bool)]| {
        let mut env = Env::new(&m, None, dir.path()).unwrap();
        env.faucet = Some(load_ed25519_signing_key(made.keys_dir.join("faucet.key")).unwrap());
        let (mut state, mut batches) = (DeskState::genesis(&env, &m).unwrap(), vec![]);
        for (slot, pays) in of {
            let items = if *pays {
                let draft = Draft::new(&mut env, &state, &[]).unwrap();
                vec![draft.item(&env, crate::wire::MempoolAction::ShieldedFaucet { payment_address_hex: to.clone() }, Some(hex::encode([*slot as u8; 32]))).unwrap()]
            } else {
                vec![]
            };
            // The first batch takes in what the pool and its faucet begin with.
            let begins = if batches.is_empty() { m.genesis_pool.as_ref().unwrap().deposits().unwrap() } else { vec![] };
            let deposits: Vec<_> = begins.into_iter().map(|(to, n)| hex::encode(Entry { of: panzk_zkvm::solana_squared::Deposit::value(n, to), brings: vec![] }.to_bytes())).collect();
            let deposits = serde_json::from_value(json!(deposits)).unwrap();
            let public = PublicPart { slot: *slot, inbox: state.ledger.inbox, deposits, prices: [1, 1, 1000], tables: env.tables_in(&items), items, ..PublicPart::default() };
            let a = assemble(&mut env, &state, &public, &[], false).unwrap();
            assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
            let cert = sign(&keys, &m.stakes(), &cert_message(&a.header.digest(&HostKeccak256)), &ALL);
            batches.push(Batch { header: a.header, cert, data: a.data, availability: a.availability });
            state = a.after;
        }
        batches
    };
    let pays = [false, true, false, true, true, false];
    let batches = history(&(1..).zip(pays).collect::<Vec<_>>());
    // Another that the same stake signed: it goes its own way after the third batch, and pays in others.
    let other = history(&[(1, false), (2, true), (3, false), (7, true), (8, false), (9, true)]);
    let w = World { m, keys, batches, steps: vec![], dir };
    for (settled, lost_history) in [(2, false), (2, true), (6, false)] {
        live_exit_file(&w, settled, lost_history);
    }
    let finds = |f: &Shared, last: usize| {
        let f = f.lock();
        // As `escape --notes` reads it.
        let told: Told = serde_json::from_value(f.note_history([0; 3]).unwrap()).unwrap();
        let commitment = f.at.ledger.get(&pool.notes).and_then(|a| a.as_vk()).and_then(|a| narrow(&a.commitment)).unwrap();
        let (history, inst) = (History::of(&told).unwrap(), f.pool.as_ref().unwrap().1);
        let account = history.account(&pool, inst, &commitment).unwrap();
        let mine = history.unspent(&Keys::new(sk, &view), &account, pool.shielded.asset);
        assert_eq!(mine.len(), pays[..last].iter().filter(|p| **p).count(), "after batch {last}");
        assert!(mine.iter().all(|o| o.note.amount == pool.pays[0]));
        // And so does whoever has the file that the follower leaves, with what Solana says of the vault.
        let file = std::fs::read(f.dir.join(crate::exit_file::NAME)).unwrap();
        let mut rest = file.strip_prefix(crate::exit_file::MAGIC).unwrap();
        let mut take = |n: usize| {
            let (a, b) = rest.split_at(n);
            rest = b;
            a
        };
        assert_eq!(u64::from_le_bytes(take(8).try_into().unwrap()), last as u64);
        let n = u64::from_le_bytes(take(8).try_into().unwrap()) as usize;
        let ledger = Ledger::from_snapshot_bytes(take(n)).unwrap();
        assert_eq!(ledger.commitment(), f.at.ledger.commitment());
        let n = u64::from_le_bytes(take(8).try_into().unwrap()) as usize;
        assert_eq!(serde_json::from_slice::<Told>(take(n)).unwrap(), told);
        assert!(rest.is_empty());
    };
    for last in 1..=pays.len() {
        let dir = tempfile::tempdir().unwrap();
        let open = |url: String| Shared { f: Mutex::new(Follower::open(dir.path(), w.m.clone(), &[url]).unwrap()), agent: ureq::Agent::new() };
        let mut f = open(server(w.honest()));
        assert_eq!(f.sees(&w.vault(1, 0, 1)), pays.len() as u64);
        // One goes on, one starts again when every server is gone, and one has kept no history at all.
        if last % 3 != 0 {
            drop(f);
            f = open("http://127.0.0.1:9".into());
        }
        if last % 3 == 2 {
            f.lock().notes = Kept::default();
        }
        let frozen = L1VaultSnapshot { frozen: true, ..w.vault(last, 0, 1) };
        assert_eq!(f.sees(&frozen), last as u64);
        finds(&f, last);
    }
    for last in 4..=pays.len() {
        let dir = tempfile::tempdir().unwrap();
        let f = Shared { f: Mutex::new(Follower::open(dir.path(), w.m.clone(), &[server(w.shows(&other, &[]))]).unwrap()), agent: ureq::Agent::new() };
        assert_eq!(f.sees(&w.vault(2, 0, 1)), other.len() as u64);
        f.lock().sources[0].url = server(w.honest());
        assert_eq!(f.sees(&L1VaultSnapshot { frozen: true, ..w.vault(last, 0, 1) }), last as u64);
        finds(&f, last);
    }
}

/// A follower that is ahead of Solana all the time writes a ledger down all the same, one that Solana has come to, so that neither a new start nor the way back to a frozen vault begins at the first batch.
#[test]
fn a_follower_that_is_always_ahead_has_a_ledger_on_the_disk() {
    let slots: Vec<u64> = (1..=70).collect();
    let w = World::new(&[30, 25, 20, 15, 10]).with(&slots, &ALL);
    let f = w.follower(&[server(w.honest())]);
    assert_eq!(f.sees(&w.vault(63, 0, 1)), 70);
    assert!(f.lock().marked == 0 && f.lock().marks.get(LEDGER).unwrap().is_none(), "Solana has not come to it");
    assert_eq!(f.sees(&w.vault(66, 0, 1)), 70);
    let written = |f: &Shared| At::from_bytes(&f.lock().marks.get(LEDGER).unwrap().unwrap()).unwrap().next;
    assert!((64..=66).contains(&written(&f)));
    assert_eq!(f.sees(&L1VaultSnapshot { frozen: true, ..w.vault(68, 0, 1) }), 68);
    assert_eq!(f.lock().at.ledger.commitment(), w.batches[67].header.post_state);
}

/// A server that takes every question and answers none does not stand before one that answers.
#[test]
fn a_silent_server_is_asked_last() {
    let silent = TcpListener::bind("127.0.0.1:0").unwrap();
    let url = format!("http://{}", silent.local_addr().unwrap());
    let w = World::new(&[30, 25, 20, 15, 10]).with(&[1, 2, 3, 4], &ALL);
    let f = w.follower(&[url, server(w.honest())]);
    f.lock().l1 = Some((w.vault(2, 0, 2), Instant::now()));
    f.catch_up().unwrap();
    assert_eq!(f.lock().at.next, 4);
    assert_eq!(f.order()[0].0, 1);
}

/// Whoever leaves a frozen vault waits for the follower that has not seen the end yet, and for no other server.
#[test]
fn who_leaves_waits_until_the_follower_has_seen_the_end() {
    let asked = |says: Vec<&'static str>| {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let mut m = World::new(&[]).m;
        m.light_client_url = format!("http://{}", listener.local_addr().unwrap());
        let n = Arc::new(Mutex::new(0));
        let count = n.clone();
        std::thread::spawn(move || {
            for mut s in listener.incoming().flatten() {
                let _ = s.read(&mut [0; 1 << 12]);
                let mut n = count.lock().unwrap();
                let body = says[(*n).min(says.len() - 1)];
                *n += 1;
                let _ = write!(s, "HTTP/1.1 200 X\r\nContent-Length: {}\r\nConnection: close\r\n\r\n{body}", body.len());
            }
        });
        crate::ops::sees_the_end(&m);
        *n.lock().unwrap()
    };
    let (goes_on, ended) = (r#"{"ok":{"role":"follower","vault":{"frozen":false}}}"#, r#"{"ok":{"role":"follower","vault":{"frozen":true}}}"#);
    assert_eq!(asked(vec![goes_on, goes_on, ended]), 3);
    assert_eq!(asked(vec![ended]), 1);
    assert_eq!(asked(vec![r#"{"ok":{"role":"light-client","vault":{"frozen":false}}}"#]), 1);
}

#[test]
fn asked_accepts_ledger_paths_up_to_max_way_only() {
    let h = "a1".repeat(32);
    assert!(asked(&format!("/ledger/{h}")));
    assert!(asked(&format!("/ledger/{h}/{h}")));
    assert!(asked(&format!("/ledger/{h}/{h}/{h}")));
    assert!(!asked("/ledger/"));
    assert!(!asked(&format!("/ledger/{h}/{h}/{h}/{h}")));
    assert!(!asked("/ledger/nothex"));
    assert!(!asked(&format!("/ledger/{}", "a1".repeat(31))));
}

#[test]
fn verify_below_tree_and_take_below_enforce_parent_commitments_and_persist() {
    use panzk_zkvm::solana_squared::{Account, VkAccount, step::wide};
    let w = World::new(&[]);
    let code = Code { tree: [0x42; 4] };
    let vk = code.digest();
    let child_k: Root = [0x11, 2, 3, 4];
    let grand_k: Root = [0x22, 5, 6, 7];
    let alice_k: Root = [0x33, 8, 9, 10];
    let alice_vk = wide(&[0x44; 4]);

    let grand_ledger = Ledger::genesis(
        vec![(alice_k, Account::Vk(VkAccount { vk: alice_vk, floor: None, commitment: wide(&[1; 4]), nonce: 0, port: vec![] }))],
        &[],
    ).unwrap();
    let grand_kept = below::Kept { batches: 1, ledger: grand_ledger, below: BTreeMap::new() };
    let child_ledger = Ledger::genesis(
        vec![(grand_k, Account::Vk(VkAccount { vk, floor: None, commitment: wide(&grand_kept.ledger.root()), nonce: 1, port: vec![] }))],
        &[],
    ).unwrap();
    let mut child_below = BTreeMap::new();
    child_below.insert(grand_k, Arc::new(grand_kept.clone()));
    let child_kept = below::Kept { batches: 1, ledger: child_ledger, below: child_below };
    let parent_ledger = Ledger::genesis(
        vec![(child_k, Account::Vk(VkAccount { vk, floor: None, commitment: wide(&child_kept.ledger.root()), nonce: 1, port: vec![] }))],
        &[],
    ).unwrap();

    let mut top = BTreeMap::new();
    top.insert(child_k, Arc::new(child_kept.clone()));
    verify_below_tree(&parent_ledger, &top, &code).expect("honest nested tree must verify");
    assert!(below_complete(&parent_ledger, &top, &code));

    let mut incomplete_child = child_kept.clone();
    incomplete_child.below.clear();
    let mut top_incomplete = BTreeMap::new();
    top_incomplete.insert(child_k, Arc::new(incomplete_child.clone()));
    assert!(!below_complete(&parent_ledger, &top_incomplete, &code));

    let mut forged_grand = grand_kept.clone();
    forged_grand.ledger = Ledger::default();
    let mut bad_child = child_kept.clone();
    bad_child.below.insert(grand_k, Arc::new(forged_grand));
    let mut top_bad = BTreeMap::new();
    top_bad.insert(child_k, Arc::new(bad_child.clone()));
    assert!(verify_below_tree(&parent_ledger, &top_bad, &code).is_err());

    let dir = tempfile::tempdir().unwrap();
    let mut f = Follower::open(dir.path(), w.m.clone(), &["http://127.0.0.1:1".into()]).unwrap();
    f.below_code = Some(code);
    f.at.ledger = parent_ledger;
    assert_eq!(f.lacks_below(), vec![child_k]);

    let honest_told = below::Kept::find(&f.at.ledger, &top, &f.of, &code, &[child_k]).unwrap().json(&code);
    let incomplete_told = below::Kept::find(&f.at.ledger, &top_incomplete, &f.of, &code, &[child_k]).unwrap().json(&code);
    assert!(f.take_below(child_k, incomplete_told).is_err(), "omitted grandchild must be rejected");
    let bad_told = below::Kept::find(&f.at.ledger, &top_bad, &f.of, &code, &[child_k]).unwrap().json(&code);
    assert!(f.take_below(child_k, bad_told).is_err(), "forged grandchild must be rejected");
    let mut wrong_outer = honest_told.clone();
    wrong_outer["commitment"] = json!(hex::encode([0xFFu8; 50]));
    assert!(f.take_below(child_k, wrong_outer).is_err(), "mismatched commitment must be rejected");

    assert_eq!(f.take_below(child_k, honest_told).unwrap(), true);
    assert!(f.lacks_below().is_empty());
    let served_outer = f.ledger_below(&[child_k]).unwrap();
    let served_inner = f.ledger_below(&[child_k, grand_k]).unwrap();
    assert_eq!(below::of_told(&served_outer).unwrap().ledger.root(), child_kept.ledger.root());
    assert_eq!(below::of_told(&served_inner).unwrap().ledger.root(), grand_kept.ledger.root());
}

/// Anybody could put an account under the key of a ledger into one that others use, with a root that nobody has the ledger of. A follower keeps the ledger all the same, and asks nobody for the other.
#[test]
fn a_follower_keeps_a_ledger_that_a_stranger_put_a_false_one_into() {
    use panzk_zkvm::solana_squared::{Account, VkAccount, step::wide};
    let w = World::new(&[]);
    let code = Code { tree: [0x42; 4] };
    let of = |commitment: Root, nonce| Account::Vk(VkAccount { vk: code.digest(), floor: None, commitment: wide(&commitment), nonce, port: vec![] });
    let (child_k, junk_k): (Root, Root) = ([0x11, 2, 3, 4], [0x22, 5, 6, 7]);
    let kept = below::Kept { batches: 1, ledger: Ledger::genesis(vec![(junk_k, of([7, 0, 0, 0], 0))], &[]).unwrap(), below: BTreeMap::new() };
    let dir = tempfile::tempdir().unwrap();
    let mut f = Follower::open(dir.path(), w.m.clone(), &["http://127.0.0.1:1".into()]).unwrap();
    f.below_code = Some(code);
    f.at.ledger = Ledger::genesis(vec![(child_k, of(kept.ledger.root(), 1)), (junk_k, of([7, 0, 0, 0], 0))], &[]).unwrap();
    assert_eq!(f.lacks_below(), vec![child_k]);
    let top = BTreeMap::from([(child_k, Arc::new(kept))]);
    let told = below::Kept::find(&f.at.ledger, &top, &f.of, &code, &[child_k]).unwrap().json(&code);
    assert!(f.take_below(child_k, told).unwrap());
    assert!(f.lacks_below().is_empty() && f.ledger_below(&[child_k]).is_ok() && f.ledger_below(&[junk_k]).is_err());
}

#[test]
fn freeze_with_unsettled_tail_preserves_settled_child_state_and_reloads_from_disk() {
    use panzk_zkvm::solana_squared::{Account, VkAccount, step::wide};
    let w = World::new(&[]);
    let code = Code { tree: [0x42; 4] };
    let vk = code.digest();
    let child_k: Root = [0x15, 2, 3, 4];
    let alice_k: Root = [0x35, 8, 9, 10];
    let alice_vk = wide(&[0x45; 4]);

    // Child state A (at L1-settled batch n) and child state B (at certified-unsettled batch n+1).
    let child_a_ledger = Ledger::genesis(
        vec![(alice_k, Account::Vk(VkAccount { vk: alice_vk, floor: None, commitment: wide(&[1; 4]), nonce: 0, port: vec![] }))],
        &[],
    ).unwrap();
    let child_a = below::Kept { batches: 1, ledger: child_a_ledger, below: BTreeMap::new() };
    let parent_n = Ledger::genesis(
        vec![(child_k, Account::Vk(VkAccount { vk, floor: None, commitment: wide(&child_a.ledger.root()), nonce: 1, port: vec![] }))],
        &[],
    ).unwrap();

    let child_b_ledger = Ledger::genesis(
        vec![(alice_k, Account::Vk(VkAccount { vk: alice_vk, floor: None, commitment: wide(&[2; 4]), nonce: 1, port: vec![] }))],
        &[],
    ).unwrap();
    let child_b = below::Kept { batches: 2, ledger: child_b_ledger, below: BTreeMap::new() };
    let parent_n1 = Ledger::genesis(
        vec![(child_k, Account::Vk(VkAccount { vk, floor: None, commitment: wide(&child_b.ledger.root()), nonce: 2, port: vec![] }))],
        &[],
    ).unwrap();

    let dir = tempfile::tempdir().unwrap();
    let mut f = Follower::open(dir.path(), w.m.clone(), &["http://127.0.0.1:1".into()]).unwrap();
    f.below_code = Some(code);

    // Take state A at batch n, then advance to unsettled batch n+1 and take state B.
    f.at.ledger = parent_n.clone();
    let mut view_a = BTreeMap::new();
    view_a.insert(child_k, Arc::new(child_a.clone()));
    let told_a = below::Kept::find(&f.at.ledger, &view_a, &f.of, &code, &[child_k]).unwrap().json(&code);
    assert_eq!(f.take_below(child_k, told_a).unwrap(), true);

    f.at.ledger = parent_n1.clone();
    let mut view_b = BTreeMap::new();
    view_b.insert(child_k, Arc::new(child_b.clone()));
    let told_b = below::Kept::find(&f.at.ledger, &view_b, &f.of, &code, &[child_k]).unwrap().json(&code);
    assert_eq!(f.take_below(child_k, told_b).unwrap(), true);
    assert_eq!(f.below.len(), 2, "both settled A and unsettled B must be retained before L1 settles n+1");

    // Reopen Follower from disk to verify BLWR01 persistence survives restart!
    drop(f);
    let mut f2 = Follower::open(dir.path(), w.m.clone(), &["http://127.0.0.1:1".into()]).unwrap();
    f2.below_code = Some(code);
    assert_eq!(f2.below.len(), 2, "both A and B must reload from disk");

    // Simulate vault freeze at batch n: parent rolls back to `parent_n`, then prunes obsolete B.
    f2.at.ledger = parent_n;
    f2.prune_below_settled().unwrap();
    assert_eq!(f2.below.len(), 1, "unsettled B must be pruned once frozen at n");
    let served = f2.ledger_below(&[child_k]).unwrap();
    assert_eq!(below::of_told(&served).unwrap().ledger.root(), child_a.ledger.root(), "GET /ledger/<child> must serve batch n state A after freeze rollback!");
}

/// A follower given `--manifest-sha256` accepts only that exact local manifest file, refuses a wrong digest, a missing file or an HTTP URL, and catches tampering on restart.
#[test]
fn a_follower_pins_its_manifest_by_sha256_and_refuses_urls_or_tampering() {
    use sha2::{Digest as _, Sha256};
    let w = World::new(&[30, 25, 20, 15, 10]);
    let dir = tempfile::tempdir().unwrap();
    let pinned = dir.path().join("pinned.toml");
    w.m.for_strangers().save(&pinned).unwrap();
    let digest = hex::encode(Sha256::digest(std::fs::read(&pinned).unwrap()));
    let bad = "00".repeat(32);

    let opts = |manifest_path: Option<PathBuf>, pin: Option<String>, data: &str| Options {
        url: vec!["http://127.0.0.1:9".into()],
        manifest: manifest_path,
        manifest_sha256: pin,
        dir: dir.path().join(data),
        bind_addr: "127.0.0.1:0".into(),
        rpc_url: None,
        max_disk: None,
    };

    // Missing --manifest, HTTP URL, and wrong digest are all refused without touching --dir.
    assert!(manifest(&opts(None, Some(digest.clone()), "no-file")).unwrap_err().contains("requires a local --manifest"));
    assert!(manifest(&opts(Some(PathBuf::from("https://solsqrd.dregg.pro/node")), Some(digest.clone()), "url")).unwrap_err().contains("never a server URL"));
    assert!(manifest(&opts(Some(pinned.clone()), Some(bad), "wrong-sha")).unwrap_err().contains("manifest sha256 is"));
    assert!(!dir.path().join("wrong-sha").exists());

    // Exact digest succeeds and persists network.toml; restarting with the same digest works.
    let loaded = manifest(&opts(Some(pinned.clone()), Some(digest.clone()), "ok")).unwrap();
    assert_eq!(loaded.vault_address_hex, w.m.vault_address_hex);
    let again = manifest(&opts(Some(pinned.clone()), Some(digest.clone()), "ok")).unwrap();
    assert_eq!(again.vault_address_hex, w.m.vault_address_hex);

    // Tampering with pinned.toml on disk is caught on restart.
    std::fs::write(&pinned, format!("{}\n# altered\n", std::fs::read_to_string(&pinned).unwrap())).unwrap();
    assert!(manifest(&opts(Some(pinned), Some(digest), "ok")).unwrap_err().contains("manifest sha256 is"));
}

/// `--max-disk` bounds the follower's directory, flips `/ready` to 503 when reached, and leaves already-kept batches and accounts readable.
#[test]
fn a_follower_stops_writing_at_its_disk_limit_and_keeps_serving() {
    assert_eq!(parse_disk_limit("20G").unwrap(), 20u64 << 30);
    assert_eq!(parse_disk_limit("512M").unwrap(), 512u64 << 20);
    assert_eq!(parse_disk_limit("64K").unwrap(), 64u64 << 10);
    assert_eq!(parse_disk_limit("4096").unwrap(), 4096);
    assert!(parse_disk_limit("0").is_err() && parse_disk_limit("10X").is_err());

    let w = World::new(&[30, 25, 20, 15, 10]).with(&[1, 2, 3, 4, 5, 6], &ALL);
    let one_len = record_frame_len("0", w.batches[0].to_bytes().len());
    // Room for two batches plus metadata, not all six.
    let limit = one_len * 2 + 128;
    let dir = tempfile::tempdir().unwrap();
    let f = Follower::open_with_limit(dir.path(), w.m.clone(), &[server(w.honest())], Some(limit)).unwrap();
    let shared = Shared { f: Mutex::new(f), agent: ureq::AgentBuilder::new().timeout(Duration::from_secs(10)).build() };
    shared.sees(&w.vault(6, 0, 1));
    let f = shared.lock();
    assert!(f.at.next >= 1 && f.at.next < 6, "stopped before writing all batches: next={}", f.at.next);
    assert!(dir_bytes(dir.path()) <= limit, "disk used {} exceeded limit {}", dir_bytes(dir.path()), limit);
    assert!(f.behind().unwrap().contains("disk limit reached"));
    let st = f.status();
    assert_eq!(st["disk_limit_bytes"], limit);
    assert!(st["disk_used_bytes"].as_u64().unwrap() <= limit);
    assert!(st["disk"]["free_bytes"].as_u64().is_some());
    // Kept batches and accounts stay readable after hitting the limit.
    assert!(f.batch(0).is_ok());
    let key = *f.at.ledger.accounts().next().unwrap().0;
    assert!(f.account(&key).is_ok());
}

/// On a frozen vault, `/ready` is 503 if the follower's batch number or state differs from Solana's frozen state, and 200 once they match.
#[test]
fn a_follower_is_not_ready_when_frozen_state_differs() {
    let w = World::new(&[30, 25, 20, 15, 10]).with(&[1, 2, 3, 4], &ALL);
    let f = w.follower(&[server(w.honest())]);
    assert_eq!(f.sees(&w.vault(2, 0, 2)), 4);
    // Suppose Solana froze at batch 2 while the follower has not rolled back from batch 4 yet.
    let frozen2 = L1VaultSnapshot { frozen: true, ..w.vault(2, 0, 1) };
    {
        let mut guard = f.lock();
        guard.l1 = Some((frozen2.clone(), Instant::now()));
        assert!(guard.behind().unwrap().contains("frozen before batch 2"));
        assert!(guard.status()["state_hex"].as_str().unwrap().len() == 100);
    }
    // After agree(), it rolls back to batch 2 and matches Solana's frozen state.
    assert_eq!(f.sees(&frozen2), 2);
    let guard = f.lock();
    assert!(guard.behind().is_none());
    assert_eq!(guard.status()["state_hex"].as_str().unwrap(), hex::encode(&frozen2.state));
}

/// A ledger inside that is whole and is not the one whose root the account has is another batch's.
#[test]
fn a_ledger_inside_is_taken_by_the_root_that_its_account_has() {
    use panzk_zkvm::solana_squared::{Account, VkAccount, step::wide};
    let w = World::new(&[]);
    let code = Code { tree: [0x42; 4] };
    let (at, inner): (Root, Root) = ([0x15, 2, 3, 4], [0x35, 8, 9, 10]);
    let of = |vk, commitment: Root| Account::Vk(VkAccount { vk, floor: None, commitment: wide(&commitment), nonce: 1, port: vec![] });
    let kept = |n: u64| below::Kept { batches: 1, ledger: Ledger::genesis(vec![(inner, of(wide(&[0x45; 4]), [n; 4]))], &[]).unwrap(), below: BTreeMap::new() };
    let (ours, other) = (kept(1), kept(2));
    let around = |k: &below::Kept| Ledger::genesis(vec![(at, of(code.digest(), k.ledger.root()))], &[]).unwrap();
    let dir = tempfile::tempdir().unwrap();
    let mut f = Follower::open(dir.path(), w.m.clone(), &["http://127.0.0.1:1".into()]).unwrap();
    f.below_code = Some(code);
    f.at.ledger = around(&ours);
    let told = |k: &below::Kept| {
        let view = BTreeMap::from([(at, Arc::new(k.clone()))]);
        below::Kept::find(&around(k), &view, &f.of, &code, &[at]).unwrap().json(&code)
    };
    let (ours, other) = (told(&ours), told(&other));
    below::of_told(&other).unwrap();
    assert!(f.take_below(at, other).unwrap_err().contains("another batch"));
    assert!(f.below.is_empty());
    assert!(f.take_below(at, ours).unwrap());
}

/// Simulated V3 account, real replay and public readers. No settlement proof is made here.
/// Match the crossings' positions in custody_span_settles_01_and_08_closed_batches,
/// using only lamports. The last header consumes nothing. Header 9 is a certified tail.
#[cfg(feature = "litesvm-backend")]
mod custody_span {
    use super::*;
    use crate::l1::{InMemoryLiteSvmL1, LiteSvmRpcServer};
    use dsig_solana_wire::{bridge_vault::VaultV3, ledger_run::Crossing, samasika::Tip};
    use panzk_zkvm::solana_squared::batch::publish;
    use panzk_zkvm::solana_squared::step::{Auth, Batch as Tape, Keys, Moves, StepLeg, Transaction, ZERO, tx_of};

    fn fixture() -> (World, InMemoryLiteSvmL1) {
        let dir = tempfile::tempdir().unwrap();
        let made = generate_cluster_configs(&KeygenOptions {
            custody: true, pool: false, max_seqs: 16, max_rounds: 1, ticket_bits: 0, tickets: 0, relays: Some(0),
            drawn: Some([74; 32]), batch_circuit: Some([7; 32]), escape_circuit: Some([8; 32]),
            execution: crate::config::L1ExecutionKind::in_room(format!("custody:{}", hex::encode([7; 32]))),
            ..KeygenOptions::new(dir.path().join("net"))
        }).unwrap();
        let m = made.manifest;
        let keys = (0..m.members.len()).map(|i| load_ed25519_signing_key(made.keys_dir.join(format!("committee-{i}.ed25519.key"))).unwrap()).collect();
        let bank = crate::cli::bootstrap_l1_with_verifier(&m, crate::vault_program::LEAN, &made.keys_dir, Some(crate::vault_program::LEAN)).unwrap();
        (World { m: m.for_strangers(), keys, batches: vec![], steps: vec![], dir }, bank)
    }

    fn history(w: &World, exits: bool, repeat: bool) -> (Vec<Batch>, Root) {
        let (mut ledger, inst) = (w.m.genesis_ledger().unwrap(), w.m.step_chain().unwrap().instance());
        let mut at = Place { instance: w.m.vault_address().unwrap(), epoch: 0, seq: 0, inbox_chain: [0; 32], tip: Tip::GENESIS, trail: [0; 32] };
        let buyer = Keys::new([11; 32]);
        let key = panzk_zkvm::solana_squared::step::home_of(&buyer.vk(), None, &ZERO, 0);
        let mut batches = vec![];
        let counts = if exits { [1, 2, 1, 1, 1, 1, 1, 1, 0, 0] } else { [1, 0, 0, 0, 0, 0, 0, 1, 0, 0] };
        for count in counts {
            let mut b = Tape::new(inst, &ledger);
            if at.seq == 0 {
                b.register(buyer.vk()).unwrap();
                assert_eq!(b.create(buyer.vk(), None, ZERO, 0).unwrap(), key);
            }
            for _ in 0..count {
                b.deposit(key, 50_000).unwrap();
            }
            if exits && matches!(at.seq, 0 | 3 | 8) {
                let mut paid = vec![Crossing::value([41; 4], 1_000)];
                if at.seq == 8 {
                    paid.push(Crossing::value([42; 4], 1_000));
                }
                let salt = [at.seq + 1, 0, 0, 0];
                let tx = tx_of(&salt, &paid, std::iter::once(key));
                let moves = Moves::lamports(-1_000 * paid.len() as i64 - 5);
                let nonce = b.ledger().get(&key).unwrap().as_vk().unwrap().nonce;
                let sig = buyer.sign(nonce, &b.leg_digest(&tx, &key, &ZERO, &moves).unwrap()).unwrap();
                b.transaction(&Transaction {
                    salt, exits: paid, fee: 5,
                    legs: vec![StepLeg { key, commitment: ZERO, moves, auth: Auth::Signed(sig) }],
                    ..Transaction::default()
                }).unwrap();
            }
            if !repeat || at.seq != 9 {
                b.tick();
            }
            let data = b.published();
            let (deposits, paid) = flows_of(&data).unwrap();
            assert_eq!(deposits.len(), count);
            assert_eq!(paid.len(), if !exits { 0 } else { match at.seq { 0 | 3 => 1, 8 => 2, _ => 0 } });
            let (zoda, coded) = publish(&data).unwrap();
            at.tip = at.tip.block(at.seq + 1).unwrap();
            let header = header_of(&at, ledger.inbox, &ledger.commitment(), &b.ledger().commitment(), &deposits, &paid, zoda).unwrap();
            let cert = sign(&w.keys, &w.m.stakes(), &cert_message(&header.digest(&HostKeccak256)), &ALL);
            let availability = Availability::open(&header, &data, &coded).unwrap();
            ledger = b.ledger().clone();
            (at.seq, at.inbox_chain, at.trail) = (at.seq + 1, header.inbox_chain, header.leaves(&HostKeccak256));
            batches.push(Batch { header, cert, data, availability });
        }
        (batches, key)
    }

    #[test]
    fn cold_follower_reads_one_plus_eight_from_public_inputs() {
        let (mut w, bank) = fixture();
        let (batches, key) = history(&w, true, false);
        w.batches = batches;
        let last = &w.batches[8].header;
        assert_ne!(last.post_state, w.batches[1].header.post_state);
        assert_eq!(last.inbox, 9);
        assert_ne!(last.post_state, w.batches[9].header.post_state);
        let account = bank.account(&bank.vault()).unwrap().unwrap();
        let mut vault = VaultV3::from_bytes(&account.data).unwrap();
        vault.batch_seq = 2;
        vault.state_root.copy_from_slice(&last.post_state[..32]);
        (vault.inbox_seq, vault.consumed_seq, vault.frozen) = (9, 9, true);
        bank.rpc.put(&last.instance, &account.owner, vault.to_bytes().to_vec()).unwrap();
        let rpc = LiteSvmRpcServer::spawn(&bank, "127.0.0.1:0").unwrap();
        w.m.l1_rpc_url = rpc.url.clone();
        assert_eq!(rpc_url(&w.m), rpc.url);
        let client = SolanaRpcL1Client::from_manifest(&w.m, None, None).unwrap();
        assert!(client.payer_lamports().is_none());
        let observed = client.observe_vault().unwrap();
        assert_eq!((observed.seq, observed.inbox, observed.frozen), (2, 9, true));
        assert_eq!(observed.state, last.post_state);
        assert!(observed.settled.is_empty());
        assert_eq!(observed.trail, [0; 32]);
        let shared = w.follower(&[server(w.honest())]);
        shared.look(&client);
        let f = shared.lock();
        assert_eq!((f.at.next, f.agreed), (9, 9), "{}", f.status());
        assert!(f.behind().is_none());
        let file = std::fs::read(f.dir.join(crate::exit_file::NAME)).unwrap();
        assert_eq!(Some(&file), f.exit_bytes().as_ref());
        assert_eq!(&file[..8], crate::exit_file::MAGIC);
        // The file names the nine batches replayed, not the two settlements that Solana counts.
        assert_eq!(u64::from_le_bytes(file[8..16].try_into().unwrap()), 9);
        let size = u64::from_le_bytes(file[16..24].try_into().unwrap()) as usize;
        let ledger = Ledger::from_snapshot_bytes(&file[24..24 + size]).unwrap();
        assert_eq!((ledger.commitment(), ledger.inbox), (last.post_state, 9));
        let opening = hex::decode(f.account(&key).unwrap()["escape"]["self"].as_str().unwrap()).unwrap();
        let record = dsig_solana_wire::wind_out::account(&observed.state, observed.inbox, &mut dsig_solana_wire::claim_run::Reader(&opening[1..]));
        assert!(record.is_ok_and(|r| r[0] == key));
    }

    // Like observe_clean, the raw V3 view carries neither a trail nor a cache of header digests.
    fn observed(w: &World, n: usize, settlements: u64) -> L1VaultSnapshot {
        let inbox = w.batches[n - 1].header.inbox;
        L1VaultSnapshot {
            seq: settlements, inbox, deposits_total_count: inbox + 1, force_slots: 10, frozen: true,
            trail: [0; 32], ..w.vault(n, 0, 0)
        }
    }

    fn held(w: &World, dir: &Path, count: usize) -> Follower {
        let mut f = Follower::open(dir, w.m.clone(), &["http://127.0.0.1:9".into()]).unwrap();
        for b in &w.batches[..count] {
            f.take(0, b, vec![]).unwrap().unwrap();
        }
        f
    }

    #[test]
    fn a_certified_tail_is_not_part_of_the_download_or_the_frozen_state() {
        let (mut w, _bank) = fixture();
        (w.batches, _) = history(&w, false, false);
        let vault = observed(&w, 9, 2);
        assert_eq!((vault.seq, vault.inbox, vault.deposits_total_count), (2, 2, 3));
        assert_eq!(w.batches[7].header.inbox, vault.inbox);
        assert_ne!(w.batches[7].header.post_state, w.batches[8].header.post_state);
        let dir = w.dir.path().join("ahead");
        let mut f = held(&w, &dir, 10);
        f.l1 = Some((L1VaultSnapshot { frozen: false, ..vault.clone() }, Instant::now()));
        f.agree().unwrap();
        assert_eq!((f.at.next, f.agreed), (10, 9));
        assert!(f.behind().is_none());
        let live = f.exit_bytes().unwrap();
        assert_eq!(&live[8..16], &9u64.to_le_bytes());
        assert_eq!(f.at.next, 10);
        f.l1 = Some((vault.clone(), Instant::now()));
        f.agree().unwrap();
        assert_eq!((f.at.next, f.at.ledger.inbox, f.agreed), (9, 2, 9));
        assert_eq!(std::fs::read(dir.join(crate::exit_file::NAME)).unwrap(), live);
        assert_eq!(f.exit_bytes().unwrap(), live);
        assert_eq!(f.status()["vault"]["seq"], 2);
        assert_eq!(f.status()["l1_seq"], 2);
        assert_eq!(f.status()["agreed_seq"], 9);
        for seq in [0, 1, 3, 4, 8] {
            assert_eq!(f.batch(seq).unwrap()["settled"], false, "state recovery supplies no historical inclusion");
        }
        f.l1.as_mut().unwrap().1 -= SILENT;
        // `/exit.ssq` is served only while `behind` is none.
        assert!(f.behind().is_some());
        drop(f);
        let mut restarted = Follower::open(&dir, w.m.clone(), &[]).unwrap();
        restarted.l1 = Some((vault, Instant::now()));
        restarted.agree().unwrap();
        assert_eq!(restarted.at.next, 9);
        assert_eq!(restarted.exit_bytes().unwrap(), live);
    }

    #[test]
    fn refused_when_no_certified_prefix_matches_or_the_observed_cut_repeats() {
        let (mut w, _bank) = fixture();
        (w.batches, _) = history(&w, false, true);
        let vault = observed(&w, 9, 2);
        assert_eq!(w.batches[8].header.post_state, w.batches[9].header.post_state);
        assert_eq!(w.batches[8].header.inbox, w.batches[9].header.inbox);
        let missing = |f: &Follower| {
            assert!(f.behind().is_some());
            assert!(f.exit_bytes().is_none());
            assert!(!f.dir.join(crate::exit_file::NAME).exists());
            assert_eq!(f.status()["shows_settled"], false);
        };
        let mut f = held(&w, &w.dir.path().join("partial"), 4);
        f.l1 = Some((vault.clone(), Instant::now()));
        f.agree().unwrap();
        missing(&f);
        assert!(f.take(0, &w.batches[5], vec![]).unwrap().is_err());
        let mut bad = w.batches[4].clone();
        bad.cert.signatures.clear();
        assert!(f.take(0, &bad, vec![]).unwrap().is_err());
        let mut bad = w.batches[4].clone();
        bad.data[0] ^= 1;
        assert!(f.take(0, &bad, vec![]).unwrap().is_err());
        missing(&f);

        let mut f = held(&w, &w.dir.path().join("mismatch"), 9);
        let mut wrong = vault.clone();
        wrong.state[0] ^= 1;
        for view in [
            wrong,
            L1VaultSnapshot { inbox: vault.inbox + 1, ..vault.clone() },
            L1VaultSnapshot { seq: 10, ..vault.clone() },
            L1VaultSnapshot { seq: 0, ..vault.clone() },
        ] {
            f.l1 = Some((view, Instant::now()));
            let _ = f.agree();
            missing(&f);
        }
        let mut f = held(&w, &w.dir.path().join("repeat"), 10);
        f.l1 = Some((vault, Instant::now()));
        let _ = f.agree();
        missing(&f);
        assert!(f.behind().unwrap().contains("ambiguous"));
        // Asked again it reads the second of the two alone. A vault that goes on is as ambiguous.
        assert_eq!(f.scan.borrow().as_ref().map(|s| (s.to, s.found)), Some((10, Some(9))));
        f.l1.as_mut().unwrap().0.frozen = false;
        f.agree().unwrap();
        assert_eq!(f.agreed, 0);
        assert!(f.behind().unwrap().contains("ambiguous"));
    }

    /// All the batches that one settlement can cover are here, an epoch of nine, and they lead elsewhere.
    #[test]
    fn batches_that_lead_elsewhere_are_thrown_away_and_agreed_ones_are_kept() {
        let (mut w, _bank) = fixture();
        (w.batches, _) = history(&w, false, false);
        (w.m.first_epoch_seqs, w.m.max_seqs_per_epoch) = (None, 9);
        let vault = observed(&w, 9, 1);
        let mut state = vault.clone();
        state.state[0] ^= 1;
        let inbox = L1VaultSnapshot { inbox: vault.inbox + 1, ..vault.clone() };
        for (i, bad) in [state, inbox].into_iter().enumerate() {
            let mut f = held(&w, &w.dir.path().join(format!("elsewhere{i}")), 8);
            f.l1 = Some((bad.clone(), Instant::now()));
            assert_eq!(f.cut(&bad), Cut::Later);
            assert!(f.asks_on());
            f.take(0, &w.batches[8], vec![]).unwrap().unwrap();
            assert_eq!(f.cut(&bad), Cut::Elsewhere(9));
            assert!(!f.asks_on(), "a tenth batch is no part of one settlement");
            assert!(f.agree().unwrap_err().contains("thrown away"));
            assert_eq!((f.at.next, f.agreed), (0, 0));
            assert!(f.kept(0).is_none() && f.wrong.is_none() && f.exit_bytes().is_none());

            // The same batches with the vault that they do lead to.
            for b in &w.batches[..9] {
                f.take(0, b, vec![]).unwrap().unwrap();
            }
            f.l1 = Some((vault.clone(), Instant::now()));
            f.agree().unwrap();
            assert_eq!((f.at.next, f.agreed), (9, 9));
            assert!(f.behind().is_none() && f.exit_bytes().is_some());

            // What was agreed stays, and the vault is said to be another's.
            f.l1 = Some((bad, Instant::now()));
            assert!(f.agree().unwrap_err().contains("another chain"));
            assert_eq!((f.at.next, f.agreed), (9, 9));
            assert!(f.wrong.is_some() && f.exit_bytes().is_none());
        }
    }

    #[test]
    fn one_to_one_keeps_the_raw_count_and_direct_digest_checks() {
        let (mut w, _bank) = fixture();
        (w.batches, _) = history(&w, false, false);
        let mut f = held(&w, &w.dir.path().join("single"), 2);
        f.l1 = Some((observed(&w, 2, 2), Instant::now()));
        f.agree().unwrap();
        assert_eq!((f.at.next, f.agreed), (2, 2));
        assert_eq!(&f.exit_bytes().unwrap()[8..16], &2u64.to_le_bytes());
        assert_eq!(f.batch(1).unwrap()["settled"], false);

        let direct = World::new(&[]).with(&[1, 2], &ALL);
        let shared = direct.follower(&[server(direct.honest())]);
        let vault = L1VaultSnapshot { frozen: true, ..direct.vault(2, 0, 2) };
        let mut bad = vault.clone();
        bad.settled[1][0] ^= 1;
        assert_eq!(shared.sees(&bad), 1);
        assert!(shared.lock().exit_bytes().is_none());
        assert_eq!(shared.sees(&vault), 2);
        let f = shared.lock();
        assert!(f.behind().is_none());
        assert_eq!(f.batch(1).unwrap()["settled"], true);
        assert_eq!(&f.exit_bytes().unwrap()[8..16], &2u64.to_le_bytes());
    }
}
