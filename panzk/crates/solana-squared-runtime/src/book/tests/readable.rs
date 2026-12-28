// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a node saved, it can read: batches of what a stranger can send, with values that nobody friendly sends, and after each of them the three readers of a state. A batch settles by its script, so a
//! state that no node reads again shows itself only when one restarts, takes a state whole, or recovers the ledger of a frozen vault.
//!
//! `SSQ_READS=<first>..<past the last>` runs other seeds, each by itself.

use dsig_solana_wire::ledger_run::token_kind;

use super::*;
use crate::da::recovery::Recovered;
use crate::seeded::Rng;

/// An account whose one-time key the stranger has.
struct Own {
    keys: Keys,
    at: Root,
    commitment: Root,
}

struct World {
    env: Env,
    state: DeskState,
    /// What a follower has, and what is recovered from the stripes.
    follows: (Ledger, BTreeMap<[u8; 32], Held>),
    recovered: Recovered,
    own: Vec<Own>,
    /// Uploads of the directory that L1's queue is in the middle of.
    parts: Vec<Vec<u8>>,
    /// Notes whose boxes have their lamports.
    boxed: Vec<PaidNote>,
    made: u8,
}

impl World {
    /// Keys, addresses and states of the network's own things, and numbers at the ends of their ranges.
    fn values(&self) -> Vec<Root> {
        let code = *self.env.code_below().unwrap();
        let mut all = vec![[0; 4], [u64::MAX; 4], [0, 1, 0, 0], [1, 0, 0, 0], [7, 0, 0, 0], [LIMIT, 0, 0, 0], Ledger::default().root(), code.vk(), code.tree, panzk_zkvm::solana_squared::step::child::Code::program()];
        for (k, a) in self.state.ledger.accounts().take(24) {
            all.push(*k);
            all.extend(a.as_vk().into_iter().flat_map(|v| [narrow(&v.vk).unwrap(), narrow(&v.commitment).unwrap()]));
        }
        all.push(self.state.ledger.root());
        all
    }

    fn fresh(&mut self) -> Keys {
        self.made += 1;
        Keys::new([self.made; 32])
    }

    /// One leg of an account of the stranger's.
    fn signed(&self, o: &Own, tx: Root, commitment: Root, moves: Moves, slot: u64) -> Option<String> {
        let v = self.state.ledger.get(&o.at)?.as_vk()?;
        let claim = Claim::Leg { tx, key: o.at, commitment, moves, before: o.commitment, vk: o.keys.vk(), nonce: v.nonce, slot };
        Some(hex::encode(o.keys.sign(v.nonce, &claim.digest(&self.env.inst)?)?.to_bytes()))
    }

    fn action(&mut self, r: &mut Rng) -> Option<(&'static str, MempoolAction)> {
        let values = self.values();
        let one = |r: &mut Rng| values[r.below(values.len() as u64) as usize];
        let slot = self.state.ledger.slot + 1;
        let own = (!self.own.is_empty()).then(|| r.below(self.own.len() as u64) as usize);
        Some(match r.below(11) {
            0 | 1 => ("an account under any key", MempoolAction::CreateAccount { vk: one(r), commitment: one(r), number: [0, 1, u64::MAX, r.next()][r.below(4) as usize], signer_pubkey_hex: None }),
            2 | 3 => {
                let (keys, commitment) = (self.fresh(), one(r));
                let (vk, at) = (keys.vk(), home_of(&keys.vk(), None, &commitment, 0));
                self.own.push(Own { keys, at, commitment });
                ("an account of the stranger's", MempoolAction::CreateAccount { vk, commitment, number: 0, signer_pubkey_hex: None })
            }
            4 => {
                let o = self.own.swap_remove(own?);
                let nonce = self.state.ledger.get(&o.at)?.as_vk()?.nonce;
                let next = if r.below(3) == 0 { self.env.code_below().unwrap().vk() } else { one(r) };
                let by = o.keys.changes(&o.at, &next, nonce, &self.env.inst)?;
                ("a change to any key", MempoolAction::ChangeKey { account: o.at, next, auth_hex: hex::encode(by.to_bytes()), then: None })
            }
            5 => {
                let (o, commitment, salt) = (&self.own[own?], one(r), [r.next(); 4]);
                let to = [address_of(&one(r)), [0; 32], [0xFF; 32]][r.below(3) as usize];
                let lamports = 1 + r.below(1_000);
                let tx = tx_of(&salt, &[Crossing::value(key_of(&to), lamports)], std::iter::once(o.at));
                let auth_hex = self.signed(o, tx, commitment, Moves::lamports(-(lamports as i64)), slot)?;
                let a = MempoolAction::TransferOrExit {
                    salt, from: o.at, from_new_commitment: commitment, to: None, to_new_commitment: None, to_new_vk: None, exit_recipient_hex: Some(hex::encode(to)),
                    lamports, asset: NATIVE, token_amount: 0, fee: 0, auth_hex, signer_pubkey_hex: None,
                };
                self.own[own?].commitment = commitment;
                ("an exit that leaves any state", a)
            }
            6 => {
                // The receiver signs too, so its key is one that the stranger has; what it begins with is anything.
                let (keys, commitment, salt) = (self.fresh(), one(r), [r.next(); 4]);
                let (o, vk) = (&self.own[own?], keys.vk());
                let to = home_of(&vk, None, &commitment, 0);
                let tx = tx_of(&salt, &[], [o.at, to].into_iter());
                let mine = self.signed(o, tx, o.commitment, Moves::lamports(-5), slot)?;
                let claim = Claim::Leg { tx, key: to, commitment, moves: Moves::lamports(5), before: commitment, vk, nonce: 0, slot };
                let theirs = hex::encode(keys.sign(0, &claim.digest(&self.env.inst)?)?.to_bytes());
                let a = MempoolAction::TransferOrExit {
                    salt, from: o.at, from_new_commitment: o.commitment, to: Some(to), to_new_commitment: Some(commitment), to_new_vk: Some(vk), exit_recipient_hex: None,
                    lamports: 5, asset: NATIVE, token_amount: 0, fee: 0, auth_hex: format!("{mine},{theirs}"), signer_pubkey_hex: None,
                };
                self.own.push(Own { keys, at: to, commitment });
                ("a payment that makes an account with anything in it", a)
            }
            7 => ("a mint", MempoolAction::BridgeMint { mint_hex: hex::encode(address_of(&one(r))), decimals: [0, 9, 255][r.below(3) as usize] }),
            8 | 9 => {
                let (at, nonce) = (own?, self.state.ledger.get(&self.own[own?].at)?.as_vk()?.nonce);
                let (o, p) = (&self.own[at], self.env.pool.as_ref()?);
                let words = |r: &mut Rng| address_of(&one(r));
                let (mut notes, mut sums) = (vec![], 0);
                for _ in 0..1 + r.below(3) {
                    let amount = [0, 1, 1 + r.below(500)][r.below(3) as usize];
                    sums += amount;
                    notes.push(PaidNote { asset: NATIVE, amount, owner_hex: hex::encode(words(r)), salt_hex: hex::encode([r.below(2) as u8 * 255; 24]) });
                }
                let made: Vec<_> = notes.iter().map(|n| n.note().unwrap()).collect();
                let salt = amm::shield_salt(&made, nonce);
                let tx = tx_of(&salt, &[], [o.at, p.notes].into_iter());
                let auth_hex = self.signed(o, tx, o.commitment, Moves::lamports(-(sums as i64)), slot)?;
                ("notes of any owner", MempoolAction::Shield { from: o.at, from_new_commitment: o.commitment, notes, records: vec![], fee: 0, auth_hex, signer_pubkey_hex: None })
            }
            _ => {
                let note = self.boxed.pop()?;
                ("a note from a box", MempoolAction::LandNote { salt: amm::shield_salt(&[note.note().unwrap()], 0), note, fee: 0, record: None, memo: [0; 32] })
            }
        })
    }

    fn entry(&mut self, r: &mut Rng) -> (&'static str, Entry) {
        let values = self.values();
        let mut any = || address_of(&values[r.below(values.len() as u64) as usize]);
        let (to, back, what) = (any(), any(), any());
        let of = |amount, kind, what: Root| Deposit { asset: NATIVE, amount, to: solana_key(&to), kind, back, what };
        let mine = self.own.last().map(|o| address_of(&o.at));
        match r.below(9) {
            8 => {
                let note = PaidNote { asset: NATIVE, amount: 1 + r.below(50), owner_hex: hex::encode(what), salt_hex: hex::encode([r.next() as u8; 24]) };
                let at = note_box(&self.env, &note, 0, [0; 32]).unwrap().0.address();
                let amount = note.amount;
                self.boxed.push(note);
                ("lamports for a box", Entry { of: Deposit::value(amount, wide(&at)), brings: vec![] })
            }
            0 => ("lamports for any address", Entry { of: of([0, 1, 10_000][r.below(3) as usize], 0, [0; 4]), brings: vec![] }),
            1..=3 => ("lamports for the stranger", Entry { of: Deposit::value_back(10_000, solana_key(&mine.unwrap_or(to)), back), brings: vec![] }),
            4 | 5 => {
                let decimals = [0, 9, 255][r.below(3) as usize];
                ("tokens for any address", Entry { of: of([0, 1, LIMIT - 1, u64::MAX][r.below(4) as usize], token_kind(decimals), key_of(&what)), brings: vec![] })
            }
            6 => {
                let brings = self.parts.pop().unwrap_or_else(|| {
                    let body = vec![r.next() as u8; 1 + r.below(6_000) as usize];
                    let mut all = oblivious_naming::forced::upload(&body).unwrap().1;
                    all.reverse();
                    let first = all.pop().unwrap();
                    self.parts = all;
                    first
                });
                let what = dsig_solana_wire::claim_run::dg(&HostKeccak256.keccak256_slices(&[b"SSQPLD01", &brings]));
                ("a part of an upload", Entry { of: of(0, KIND_SEAL, what), brings })
            }
            _ => {
                let brings = vec![r.next() as u8; r.below(200) as usize];
                ("a call", Entry { of: of(5, CALL, message_salt(&brings)), brings })
            }
        }
    }

    /// The batch, and what each reader says of the state after it.
    fn batch(&mut self, entries: Vec<Entry>, actions: Vec<MempoolAction>) -> (Assembled, Vec<String>) {
        let public = PublicPart {
            slot: self.state.tip.slot + 1, inbox: self.state.ledger.inbox, deposits: entries.iter().map(|e| e.to_bytes().into()).collect(), prices: [1, 1, 1_000],
            items: actions.into_iter().map(PublicItem::from).collect(), ..PublicPart::default()
        };
        let a = assemble(&mut self.env, &self.state, &public, &[], true).unwrap();
        assert_eq!(a.deposits.len(), entries.len(), "an entry of L1's queue holds up a batch");
        let mut wrong = vec![];
        // A restart, and a state taken whole.
        let bytes = a.after.to_bytes();
        match DeskState::from_bytes(&self.env, &bytes) {
            Err(e) => wrong.push(format!("a node: {e}")),
            Ok(s) if s.to_bytes() != bytes || s.ledger.commitment() != a.header.post_state => wrong.push("a node reads another state".into()),
            Ok(_) => {}
        }
        // The restart that goes on by the log.
        match Script::from_bytes(&a.script.to_bytes()).ok_or("a script that does not read".to_string()).and_then(|s| again(&mut self.env, &self.state, &s, &a.header)) {
            Err(e) => wrong.push(format!("the log: {e}")),
            Ok(s) if s.to_bytes() != bytes => wrong.push("the log makes another state".into()),
            Ok(_) => {}
        }
        if let Err(e) = crate::follow::reads_back(a.header.seq, &mut self.follows, &a.data, &a.header.post_state) {
            wrong.push(format!("a follower: {e}"));
        }
        if let Err(e) = self.recovered.take(a.header.seq, &a.data).and_then(|()| self.recovered.whole(self.env.code_below().ok())) {
            wrong.push(format!("the recovery: {e}"));
        }
        self.state = a.after.clone();
        (a, wrong)
    }
}

/// Every state that a stranger's actions and entries lead to reads again, by a node that restarts, by a follower, and by whoever recovers the ledger from what was published.
#[test]
fn what_a_node_saved_it_can_read() {
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions { max_seqs: 8, max_rounds: 1, ticket_bits: 0, execution: L1ExecutionKind::in_room(crate::cli::ROOM), ..KeygenOptions::new(dir.path().join("net")) };
    let m = generate_cluster_configs(&options).unwrap().manifest;
    let seeds = std::env::var("SSQ_READS").ok().and_then(|s| s.split_once("..").map(|(a, b)| a.parse().unwrap()..b.parse().unwrap())).unwrap_or(0u64..12);
    let (mut ran, mut why_not, mut bad) = (BTreeMap::<&str, [u32; 2]>::new(), BTreeMap::<String, u32>::new(), vec![]);
    for seed in seeds {
        let env = Env::new(&m, None, &dir.path().join("node")).unwrap();
        let state = DeskState::genesis(&env, &m).unwrap();
        let follows = (state.ledger.clone(), BTreeMap::new());
        let recovered = Recovered::begin(state.ledger.clone(), vec![], state.notes.as_deref());
        let mut w = World { env, state, follows, recovered, own: vec![], parts: vec![], boxed: vec![], made: 0 };
        let begins: Vec<_> = m.genesis_pool.as_ref().unwrap().deposits().unwrap().into_iter().chain(m.genesis_markets.as_ref().unwrap().deposits().unwrap().into_iter().map(|(k, n)| (solana_key(&k), n))).collect();
        w.batch(begins.into_iter().map(|(k, n)| Entry { of: Deposit::value(n, k), brings: vec![] }).collect(), vec![]);
        let mut r = Rng(seed);
        for n in 0..10 {
            let (whats, entries): (Vec<_>, Vec<_>) = (0..r.below(5)).map(|_| w.entry(&mut r)).unzip();
            let (names, actions): (Vec<_>, Vec<_>) = (0..1 + r.below(6)).filter_map(|_| w.action(&mut r)).unzip();
            let said = format!("{whats:?} {actions:?}");
            whats.iter().for_each(|k| ran.entry(k).or_default()[0] += 1);
            let (a, wrong) = w.batch(entries, actions);
            names.iter().zip(&a.results).for_each(|(k, x)| ran.entry(k).or_default()[usize::from(x.is_err())] += 1);
            for (k, e) in names.iter().zip(&a.results).filter_map(|(k, x)| Some((*k, x.as_ref().err()?))) {
                *why_not.entry(format!("{k}: {}", e.chars().filter(|c| !c.is_ascii_digit()).take(110).collect::<String>())).or_default() += 1;
            }
            if !wrong.is_empty() {
                let ok: Vec<_> = names.iter().zip(&a.results).filter(|x| x.1.is_ok()).map(|x| x.0).collect();
                println!("seed {seed} batch {n}: {wrong:?} after {ok:?} and {whats:?}\n    {}", &said[..said.len().min(1_500)]);
                bad.push((seed, n, wrong));
                break;
            }
        }
    }
    ran.iter().for_each(|(k, [yes, no])| println!("{k}: {yes} ran, {no} refused"));
    why_not.iter().for_each(|(k, n)| println!("  {n} refused, {k}"));
    assert!(bad.is_empty(), "states that nobody reads again: {bad:?}");
}

/// A ledger inside that many batches settled, and one inside that, come back from what those batches published and from nothing else: whoever leaves a frozen vault has no node to ask. And what a batch
/// publishes of them is as long as what it did, however large they have become: nobody asks how long it is before the batch is locked.
#[test]
fn ledgers_inside_come_back_from_what_many_batches_published() {
    use crate::below::{Act, Kept, Next};
    use panzk_zkvm::solana_squared::step::child;
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions { max_seqs: 8, max_rounds: 1, ticket_bits: 0, execution: L1ExecutionKind::in_room(crate::cli::ROOM), ..KeygenOptions::new(dir.path().join("net")) };
    let m = generate_cluster_configs(&options).unwrap().manifest;
    let env = Env::new(&m, None, &dir.path().join("node")).unwrap();
    let mut state = DeskState::genesis(&env, &m).unwrap();
    let code = *env.code_below().unwrap();
    let mut recovered = Recovered::begin(state.ledger.clone(), vec![], state.notes.as_deref());
    // A batch of the network that does `does`, and leaves the ledgers `below`: how much it published.
    let mut batch = |state: &mut DeskState, below: BTreeMap<Root, Arc<Kept>>, does: &dyn Fn(&mut Batch)| {
        let mut b = Batch::new(env.inst, &state.ledger);
        b.tick();
        does(&mut b);
        let after = DeskState { seq: state.seq + 1, ledger: b.ledger().clone(), below, ..state.clone() };
        let mut tape = b.proving_tape();
        tape.far.extend(crate::da::recovery::beside(state, &after).unwrap());
        let data = tape.published();
        recovered.take(state.seq, &data).unwrap();
        recovered.whole(Some(&code)).unwrap();
        assert!(recovered.ledger.root() == after.ledger.root() && recovered.below == after.below, "batch {} came back otherwise", state.seq);
        *state = after;
        data.len()
    };
    let settles = |n: u64, at: Root, post: Root| Transaction { salt: [n, 1, 0, 0], legs: vec![leg(at, post, 0, (NATIVE, 0), Auth::Claimed)], ..Transaction::default() };
    let begin = |b: &mut Batch| { let _ = b.register(code.vk()); b.create(code.vk(), None, Ledger::default().root(), 0).unwrap(); };
    let at = home_of(&code.vk(), None, &Ledger::default().root(), 0);
    batch(&mut state, BTreeMap::new(), &begin);
    let (outer, inner) = (child::below(&env.of, &at), child::below(&child::below(&env.of, &at), &at));
    let mut lens = vec![];
    for n in 0..60u64 {
        let mut kept = state.below.get(&at).map_or_else(Kept::default, |k| Kept::clone(k));
        let mut b = Batch::new(outer.instance(), &kept.ledger);
        if n == 0 {
            begin(&mut b);
        }
        for i in 0..8 {
            b.register([100 * n + i + 1, 1, 0, 0]).unwrap();
            b.create([100 * n + i + 1, 1, 0, 0], None, PLAIN, 0).unwrap();
        }
        // Every third batch settles the ledger that is inside this one.
        if n % 3 == 2 {
            let had = kept.below.get(&at).map_or_else(Kept::default, |k| Kept::clone(k));
            let acts: Vec<_> = (0..4).map(|i| Act::Open { vk: [100 * n + i + 1, 2, 0, 0], commitment: PLAIN, number: 0 }).collect();
            let next = Next::of(&inner, &code, &had, &[], &acts).unwrap().after;
            b.transaction(&settles(n, at, next.ledger.root())).unwrap();
            kept.below.insert(at, Arc::new(next));
        }
        (kept.ledger, kept.batches) = (b.ledger().clone(), n + 1);
        let root = kept.ledger.root();
        lens.push(batch(&mut state, [(at, Arc::new(kept))].into(), &|b| b.transaction(&settles(n, at, root)).unwrap()));
    }
    let kept = &state.below[&at];
    assert_eq!((kept.ledger.accounts().count(), kept.below[&at].ledger.accounts().count(), kept.below[&at].batches), (481, 80, 20));
    println!("published by batch: {lens:?}");
    // The third batch and the last did as much.
    assert!(lens[59] < lens[2] + 1_000, "the last batch published {} bytes, and the third {}", lens[59], lens[2]);
}

/// A ledger inside that is longer than 64 MiB reads as every other: a reader with a limit there would refuse a state that all nodes make.
#[test]
#[ignore = "it makes 320,000 accounts (1 min)"]
fn a_large_ledger_inside_reads() {
    use crate::below::Kept;
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions { max_seqs: 8, max_rounds: 1, ticket_bits: 0, execution: L1ExecutionKind::in_room(crate::cli::ROOM), ..KeygenOptions::new(dir.path().join("net")) };
    let m = generate_cluster_configs(&options).unwrap().manifest;
    let env = Env::new(&m, None, &dir.path().join("node")).unwrap();
    let mut state = DeskState::genesis(&env, &m).unwrap();
    let code = *env.code_below().unwrap();
    let n = 320_000;
    let accounts = (0..n).map(|i| ([i + 1, 9, 9, 9], panzk_zkvm::solana_squared::step::account(&[i + 1, 0, 0, 0], &PLAIN))).collect();
    let ledger = Ledger::genesis(accounts, &(0..n).map(|i| [i + 1, 0, 0, 0]).collect::<Vec<_>>()).unwrap();
    assert!(ledger.to_snapshot_bytes().len() > 64 << 20);
    let mut b = Batch::new(env.inst, &state.ledger);
    b.register(code.vk()).unwrap();
    let at = b.create(code.vk(), None, Ledger::default().root(), 0).unwrap();
    b.transaction(&Transaction { salt: PLAIN, legs: vec![leg(at, ledger.root(), 0, (NATIVE, 0), Auth::Claimed)], ..Transaction::default() }).unwrap();
    state.ledger = b.ledger().clone();
    state.below = [(at, Arc::new(Kept { batches: 1, ledger, below: BTreeMap::new() }))].into();
    let bytes = state.to_bytes();
    assert!(DeskState::from_bytes(&env, &bytes).unwrap().to_bytes() == bytes);
}

/// A change of key can have another action in it, and that one another. JSON is read to a depth of 128, and an action in a batch, in a proposal and in a script is some levels deeper than by itself: what
/// goes into a batch has to be read out of each of them.
#[test]
fn an_action_in_an_action_reads_wherever_it_is() {
    let dir = tempfile::tempdir().unwrap();
    let options = KeygenOptions { max_seqs: 8, max_rounds: 1, ticket_bits: 0, execution: L1ExecutionKind::in_room(crate::cli::ROOM), ..KeygenOptions::new(dir.path().join("net")) };
    let m = generate_cluster_configs(&options).unwrap().manifest;
    let mut env = Env::new(&m, None, &dir.path().join("node")).unwrap();
    let genesis = DeskState::genesis(&env, &m).unwrap();
    let begins: Vec<Entry> = m.genesis_pool.as_ref().unwrap().deposits().unwrap().into_iter().map(|(k, n)| Entry { of: Deposit::value(n, k), brings: vec![] }).collect();
    let mut state = genesis;
    let go = |env: &mut Env, state: &mut DeskState, entries: &[Entry], actions: Vec<MempoolAction>| {
        let public = PublicPart {
            slot: state.tip.slot + 1, inbox: state.ledger.inbox, deposits: entries.iter().map(|e| e.to_bytes().into()).collect(), prices: [1, 1, 1_000],
            items: actions.into_iter().map(PublicItem::from).collect(), ..PublicPart::default()
        };
        let a = assemble(env, state, &public, &[], true).unwrap();
        let reads = [PublicPart::from_bytes(&public.to_bytes()).is_ok(), again(env, state, &Script::from_bytes(&a.script.to_bytes()).unwrap(), &a.header).is_ok()];
        (a, reads)
    };
    state = go(&mut env, &mut state, &begins, vec![]).0.after;
    let keys: Vec<Keys> = (1..=126u8).map(|n| Keys::new([n; 32])).collect();
    let at: Vec<Root> = keys.iter().map(|k| home_of(&k.vk(), None, &PLAIN, 0)).collect();
    for some in keys.chunks(4) {
        let a = go(&mut env, &mut state, &[], some.iter().map(|k| MempoolAction::CreateAccount { vk: k.vk(), commitment: PLAIN, number: 0, signer_pubkey_hex: None }).collect()).0;
        assert!(a.results.iter().all(Result::is_ok), "{:?}", a.results);
        state = a.after;
    }
    let inst = m.step_chain().unwrap().instance();
    // Each goes over to a key that is registered, which is the least that a change does.
    let nested = |n: usize| {
        (0..n).fold(None, |then: Option<Box<MempoolAction>>, i| {
            let next = keys[(i + 1) % keys.len()].vk();
            Some(Box::new(MempoolAction::ChangeKey { account: at[i], next, auth_hex: hex::encode(keys[i].changes(&at[i], &next, 0, &inst).unwrap().to_bytes()), then }))
        }).map(|a| *a).unwrap()
    };
    // The terminal payment names both parties and can repeat an account
    // already named by a change. No signature is needed to enumerate them.
    let pay = MempoolAction::TransferOrExit {
        salt: PLAIN, from: at[1], from_new_commitment: PLAIN, to: Some(at[2]), to_new_commitment: Some(PLAIN),
        to_new_vk: None, exit_recipient_hex: None, lamports: 1, asset: NATIVE, token_amount: 0,
        fee: 0, auth_hex: String::new(), signer_pubkey_hex: None,
    };
    assert_eq!(touches(&env, &pay), [at[1], at[2]]);
    let change = |account, then| MempoolAction::ChangeKey {
        account, next: PLAIN, auth_hex: String::new(), then: Some(Box::new(then)),
    };
    let payment = change(at[0], change(at[1], pay));
    assert_eq!(touches(&env, &payment), [at[0], at[1], at[1], at[2]]);
    let mut most = 0;
    for n in [1, 2, 4, 8, 12, 16, 24, 32, 48, 64, 96, 120, 126] {
        let action = nested(n);
        assert_eq!(touches(&env, &action), at[..n].iter().rev().copied().collect::<Vec<_>>());
        let sent = serde_json::to_vec(&action).unwrap();
        let alone = serde_json::from_slice::<MempoolAction>(&sent).is_ok();
        let (a, reads) = go(&mut env, &mut state, &[], vec![action]);
        println!("{n} changes in one another, {} bytes: read alone {alone}, ran {}, read in a batch and made again {reads:?} {}", sent.len(), a.results[0].is_ok(), a.results[0].as_ref().err().cloned().unwrap_or_default());
        assert!(a.results[0].is_err() || reads == [true; 2], "a batch takes an action that nobody reads out of it");
        if a.results[0].is_ok() { most = n }
    }
    assert!(most > 0);
}
