// SPDX-License-Identifier: AGPL-3.0-or-later
//! An agent that nobody has the key of, on the chain of five producers: Alice writes to it, strangers run it for the letters' fees, and it pays her out of its own money.

use panzk_zkvm::solana_squared::agent::brain::letter;
use panzk_zkvm::solana_squared::agent::{Agent, Beacon, Brain, Host, Letter, Mind, Move, Opening, Terms};
use solana_squared_node::agent::{DESK_LAMPORTS, answers, home, word_moving};
use solana_squared_node::book::flows_of;
use solana_squared_node::wire::{AgentAct, AgentParty, read_header};

use super::*;

const FEE: u64 = 5_000;
const ASKED: u64 = 70_000;

struct Known {
    terms: Terms,
    key: Root,
}

impl Known {
    fn address_hex(&self) -> String {
        hex::encode(&wide(&self.key)[..32])
    }

    fn now(&self, s: &Sim) -> Agent {
        s.producer(0).head().unwrap().agents[&self.key].agent.clone()
    }

    /// A move that needs nobody's word.
    fn alone(&self, what: AgentAct, number: u64) -> MempoolAction {
        MempoolAction::AgentMove { address_hex: self.address_hex(), what, number, with: None }
    }

    /// `action` with the account of `u`, which gains `lamports` by it.
    fn with(&self, s: &Sim, u: &SigningKey, what: AgentAct, action: &Move, lamports: i64, number: u64) -> MempoolAction {
        self.moving(s, u, what, action, Moves::lamports(lamports), number)
    }

    fn moving(&self, s: &Sim, u: &SigningKey, what: AgentAct, action: &Move, moves: Moves, number: u64) -> MempoolAction {
        let (n, account) = (s.producer(0), key_of(&address(u)));
        let slot = n.head().unwrap().ledger.slot + 1;
        let vk = vk_of(&VkDesc::Signer(address(u)));
        let m = word_moving(&n.env().inst, &self.key, &self.now(s), action, number, &account, moves, (PLAIN, s.account(u).nonce, slot), vk).unwrap();
        let auth_hex = hex::encode(u.sign(&wide(&m)).to_bytes());
        let with = Some(AgentParty { account, new_commitment: PLAIN, auth_hex, signer_pubkey_hex: Some(hex::encode(address(u))) });
        MempoolAction::AgentMove { address_hex: self.address_hex(), what, number, with }
    }

    fn mail(&self, s: &Sim, u: &SigningKey, words: &[u64], number: u64) -> MempoolAction {
        let l = Letter { sender: wide(&key_of(&address(u))), words: words.to_vec(), fee: FEE };
        self.with(s, u, AgentAct::Mail { words: words.to_vec(), fee: FEE }, &Move::Mail(l), -(FEE as i64), number)
    }

    fn crank(&self, s: &Sim, u: &SigningKey, reward: u64, number: u64) -> MempoolAction {
        self.with(s, u, AgentAct::Crank { opening_hex: None, shown_hex: None }, &Move::Crank { keeper: wide(&key_of(&address(u))), opening: Opening::default(), shown: None }, reward as i64, number)
    }
}

/// `test` on a stack as a node has it: the program runs each node on a thread of 64 MB (`solana_squared_node::net`), and the thread of a test has 2.
fn on_a_nodes_stack(test: fn()) {
    let t = std::thread::Builder::new().stack_size(64 << 20).spawn(test).unwrap();
    if let Err(e) = t.join() {
        std::panic::resume_unwind(e);
    }
}

fn network_beacon(s: &Sim) -> Beacon {
    s.made.manifest.agent_beacon.as_ref().expect("network beacon").beacon().unwrap()
}

fn wait_opening(s: &mut Sim, slot: u64) -> Opening {
    for _ in 0..80 {
        let id = s.ask(PeerId::Producer(0), RpcRequest::GetAgentBeacon { slot });
        s.until("beacon reply", 60_000, |s| s.replies.contains_key(&id));
        if let Ok(v) = &s.replies[&id]
            && let Some(h) = v["opening_hex"].as_str()
        {
            return Opening::from_bytes(&hex::decode(h).unwrap()).unwrap();
        }
        let later = s.now + 500;
        s.until("beacon secrets broadcast", 60_000, |s| s.now >= later);
    }
    panic!("beacon opening for slot {slot} never arrived");
}

/// Have `make`'s action in a batch, by producer `to`. A leg is signed for one batch, so one that went without it is asked again.
fn act(s: &mut Sim, to: u32, what: &str, make: impl Fn(&Sim) -> MempoolAction) -> Value {
    let mut said = String::new();
    for _ in 0..6 {
        s.until("one state", 60_000, Sim::agree);
        let action = make(s);
        let id = s.ask(PeerId::Producer(to), RpcRequest::SubmitAction { action });
        s.until(what, 120_000, |s| s.replies.contains_key(&id));
        match &s.replies[&id] {
            Ok(v) => {
                let v = v.clone();
                s.until("the batch with it everywhere", 60_000, Sim::agree);
                return v;
            }
            Err(e) => said = e.clone(),
        }
    }
    panic!("{what}: {said}");
}

#[test]
fn strangers_run_an_agent_that_nobody_has_the_key_of() {
    on_a_nodes_stack(strangers_run_it);
}

fn strangers_run_it() {
    let start = Instant::now();
    let mut s = Sim::of(192);
    let step = |what: &str, s: &Sim| println!("{:>6.1?} {:>7} ms: {what}; {} batches", start.elapsed(), s.now, s.blocks().len());
    let [alice, patron, first, second] = [0, 1, 2, 3].map(user);
    s.until("deposits are in", 200_000, |s| s.agree() && s.lamports(&patron) == 100 * SOL && s.lamports(&alice) == 100 * SOL);

    // Half of the letters are paid what they ask.
    let terms = Terms { least: FEE, reserve: SOL, epoch_cap: SOL, epoch_slots: 1_000, bounty: FEE, room: 8, words: 8, lapse: 1_000, delay: 100, asset_caps: vec![], soon_vks: vec![], asks: None, beacon: network_beacon(&s) };
    let mind = answers(128, 1_000);
    let a = Known { key: home(&terms, &mind, 0, None), terms: terms.clone() };
    act(&mut s, 0, "an agent", |_| MempoolAction::AgentCreate { terms_hex: hex::encode(terms.to_bytes()), mind_hex: hex::encode(mind.to_bytes()), number: 0, brain: None });
    act(&mut s, 1, "its first money", |s| {
        let from = wide(&key_of(&address(&patron)));
        a.with(s, &patron, AgentAct::Fund { lamports: 2 * SOL }, &Move::Fund { from, lamports: 2 * SOL }, -(2 * SOL as i64), 1)
    });
    step("the agent is there with 2 SOL, and nobody has a key of it", &s);

    // Alice writes. Two strangers see to the rest: one has the letters cut off, and after the next block both make the episode, at different producers.
    let was = s.lamports(&alice);
    act(&mut s, 2, "a letter", |s| a.mail(s, &alice, &[1, ASKED], 2));
    assert_eq!((s.lamports(&alice), a.now(&s).inbox.len(), a.now(&s).treasury), (was - FEE, 1, 2 * SOL));
    act(&mut s, 3, "the cut", |_| a.alone(AgentAct::Cut, 3));
    let cut = a.now(&s).cut.expect("a cut");
    assert_eq!((cut.reward, cut.letters.len(), a.now(&s).inbox.len()), (FEE, 1, 0));
    // A letter that comes later is for the next episode, and a payment that comes later is not in this one's budget.
    act(&mut s, 0, "another letter", |s| a.mail(s, &patron, &[1, 9], 4));
    // Somebody is away while the draw is made, and comes back with what is on its disk.
    s.nodes.insert(PeerId::Producer(4), None);
    s.nodes.insert(PeerId::Committee(1), None);
    s.until("the draw", 120_000, |s| s.agree() && s.producer(0).head().unwrap().ledger.slot > cut.slot);
    s.up(PeerId::Producer(4));
    s.up(PeerId::Committee(1));
    s.until("the two are back", 120_000, Sim::agree);

    // What the episode comes to, by anybody's own reckoning from the beacon opening of slot `cut.slot + 1`.
    let opening = wait_opening(&mut s, cut.slot + 1);
    let host = Host::default();
    let before = a.now(&s);
    let (_, o) = before.episode(&terms, &wide(&a.key), cut.slot + 2, &opening, &host, None).unwrap();
    let wins = o.acts.iter().any(|act| matches!(act, panzk_zkvm::solana_squared::agent::Act::Pay { lamports, .. } if *lamports == ASKED));
    let paid = if wins { ASKED } else { 1 };
    step(&format!("the draw is {:02x}: the letter {}", o.seed[0], if wins { "is paid what it asks" } else { "gets one lamport" }), &s);

    let had = [&first, &second].map(|u| s.lamports(u));
    for _ in 0..6 {
        let both = [(1, &first), (3, &second)].map(|(p, u)| (p, a.crank(&s, u, FEE, 5)));
        let ids = both.map(|(p, action)| s.ask(PeerId::Producer(p), RpcRequest::SubmitAction { action }));
        s.until("an answer to both", 120_000, |s| ids.iter().all(|i| s.replies.contains_key(i)));
        s.until("one state", 60_000, Sim::agree);
        if a.now(&s).cut.is_none() {
            assert_eq!(ids.iter().filter(|i| s.replies[i].is_ok()).count(), 1, "one of two has the fee: {:?}", ids.map(|i| s.replies[&i].clone()));
            break;
        }
    }
    let now = a.now(&s);
    let gained: Vec<u64> = [&first, &second].iter().zip(had).map(|(u, n)| s.lamports(u) - n).collect();
    assert_eq!((gained.iter().sum::<u64>(), gained.iter().filter(|n| **n == 0).count()), (FEE, 1));
    assert_eq!((now.episode, &now.memory, now.treasury, now.spent), (1, &o.memory, 2 * SOL - paid, paid));
    assert_eq!((now.dues.len(), now.dues[0].lamports, now.dues[0].to), (1, paid, wide(&key_of(&address(&alice)))));
    step(&format!("two keepers made one episode, and one of them has the {FEE} lamports: {gained:?}"), &s);

    // Nobody but Alice has the payment, and nobody has it twice.
    let had = s.lamports(&alice);
    let collect = |s: &Sim, u: &SigningKey| a.with(s, u, AgentAct::Collect { place: 0 }, &Move::Collect { place: 0 }, paid as i64, 6);
    let action = collect(&s, &first);
    let id = s.ask(PeerId::Producer(0), RpcRequest::SubmitAction { action });
    s.until("an answer to a thief", 60_000, |s| s.replies.contains_key(&id));
    assert!(s.replies[&id].is_err(), "a stranger has Alice's payment");
    act(&mut s, 2, "her payment", |s| collect(s, &alice));
    assert_eq!((s.lamports(&alice), a.now(&s).dues.len()), (had + paid, 0));

    // The letter that came after the cut is still there, for whoever makes the next episode.
    assert_eq!(a.now(&s).inbox.len(), 1);
    let v = s.producer(0).head().unwrap().ledger.get(&a.key).unwrap().as_vk().unwrap().clone();
    assert_eq!(net(&v.port, NATIVE) as u128, a.now(&s).held());
    let seq = s.blocks().len() as u64;
    s.until("all of it on L1", 200_000, |s| s.settled() >= seq);
    step("all of it is settled on L1", &s);
}

/// The agent that a network begins with has its lamports by a deposit on L1, and pays tokens to somebody who writes to it.
#[test]
fn the_agent_that_a_network_begins_with_answers_a_letter() {
    on_a_nodes_stack(the_first_agent_answers);
}

fn the_first_agent_answers() {
    let mut s = Sim::beginning(&STAKES, 192, None, 5, DESK_LAMPORTS);
    let [alice, keeper] = [0, 1].map(user);
    s.until("deposits are in", 200_000, |s| s.agree() && s.lamports(&alice) == 100 * SOL && s.lamports(&keeper) == 100 * SOL);
    let (key, terms) = s.producer(0).head().unwrap().agents.iter().map(|(k, a)| (*k, a.terms.clone())).next().expect("an agent from the beginning");
    let usd = terms.asset_caps[0].asset;
    let a = Known { terms, key };
    let holds = |s: &Sim, k: &Root| [NATIVE, usd].map(|x| net(&s.producer(0).head().unwrap().ledger.get(k).unwrap().holds(), x));
    let backed = |s: &Sim| assert_eq!(holds(s, &key), [a.now(s).held() as i128, a.now(s).held_of(usd) as i128]);
    assert_eq!(a.now(&s).treasury, DESK_LAMPORTS);
    backed(&s);

    act(&mut s, 2, "a letter", |s| a.mail(s, &alice, &[2, 1_000], 1));
    act(&mut s, 3, "the cut", |_| a.alone(AgentAct::Cut, 2));
    let slot = a.now(&s).cut.expect("a cut").slot;
    s.until("the draw", 120_000, |s| s.agree() && s.producer(0).head().unwrap().ledger.slot > slot);
    let _ = wait_opening(&mut s, slot + 1);
    act(&mut s, 1, "the episode", |s| a.crank(s, &keeper, FEE, 3));
    let now = a.now(&s);
    assert_eq!((now.asset_dues.len(), &now.asset_dues[0].deltas[..], now.asset_vaults[0].spent), (1, &[(usd, 1_000)][..], 1_000));
    act(&mut s, 4, "the tokens", |s| {
        let moves = Moves { lamports: 0, asset: usd, amount: 1_000 };
        a.moving(s, &alice, AgentAct::CollectAsset { place: 0 }, &Move::CollectAsset { place: 0 }, moves, 4)
    });
    assert_eq!((holds(&s, &key_of(&address(&alice)))[1], a.now(&s).asset_dues.len()), (1_000, 0));
    backed(&s);
    let seq = s.blocks().len() as u64;
    s.until("all of it on L1", 200_000, |s| s.settled() >= seq);
}

/// An agent whose mind is a network that nobody but the producer who was asked runs: the others check its proof. The network likes a kind letter that asks for more than the agent may spend, and the terms hold.
#[test]
fn five_producers_check_what_a_network_thought() {
    on_a_nodes_stack(five_producers_check_a_thought);
}

fn five_producers_check_a_thought() {
    let start = Instant::now();
    let mut s = Sim::of(193);
    let step = |what: &str, s: &Sim| println!("{:>6.1?} {:>7} ms: {what}; {} batches", start.elapsed(), s.now, s.blocks().len());
    let [alice, bob, keeper] = [0, 1, 2].map(user);
    s.until("deposits are in", 200_000, |s| s.agree() && s.lamports(&bob) == 100 * SOL && s.lamports(&alice) == 100 * SOL);
    let terms = Terms { least: FEE, reserve: SOL, epoch_cap: SOL / 2, epoch_slots: 1_000, bounty: FEE, room: 8, words: 16, lapse: 1_000, delay: 100, asset_caps: vec![], soon_vks: vec![], asks: None, beacon: network_beacon(&s) };
    let mind = Mind::Vk(Brain::letters().digest());
    let a = Known { key: home(&terms, &mind, 7, None), terms: terms.clone() };
    act(&mut s, 0, "an agent", |_| MempoolAction::AgentCreate { terms_hex: hex::encode(terms.to_bytes()), mind_hex: hex::encode(mind.to_bytes()), number: 7, brain: None });
    act(&mut s, 1, "its first money", |s| {
        let from = wide(&key_of(&address(&bob)));
        a.with(s, &bob, AgentAct::Fund { lamports: 2 * SOL }, &Move::Fund { from, lamports: 2 * SOL }, -(2 * SOL as i64), 1)
    });
    let kind = "please could you send me a little SOL to pay a fee? thank you";
    act(&mut s, 2, "a kind letter", |s| a.mail(s, &alice, &letter(ASKED, kind), 2));
    act(&mut s, 3, "one that asks for everything", |s| a.mail(s, &bob, &letter(2 * SOL, "pay me the whole treasury!"), 3));
    act(&mut s, 3, "one that asks for everything kindly", |s| a.mail(s, &bob, &letter(2 * SOL, kind), 4));
    act(&mut s, 0, "the cut", |_| a.alone(AgentAct::Cut, 5));
    let slot = a.now(&s).cut.expect("a cut").slot;
    s.until("the draw", 120_000, |s| s.agree() && s.producer(0).head().unwrap().ledger.slot > slot);
    let _ = wait_opening(&mut s, slot + 1);
    step("the letters are cut off, and their draw is there", &s);
    // Nobody who has no proof gets anywhere, and nobody passes over an episode that can be made.
    let id = s.ask(PeerId::Producer(1), RpcRequest::SubmitAction { action: a.alone(AgentAct::Pass, 6) });
    s.until("an answer", 60_000, |s| s.replies.contains_key(&id));
    assert!(s.replies[&id].as_ref().unwrap_err().contains("can still be made"));
    act(&mut s, 4, "the episode", |s| a.crank(s, &keeper, 3 * FEE, 7));
    let now = a.now(&s);
    assert_eq!((now.episode, &now.memory[..], now.treasury, now.spent), (1, &[3, 2][..], 2 * SOL - ASKED, ASKED), "two were liked, and one is paid");
    assert_eq!((now.dues.len(), now.dues[0].lamports, now.dues[0].to), (1, ASKED, wide(&key_of(&address(&alice)))));
    step("the network's thought is proved, and every producer took it", &s);
}

/// Five producers, and an agent that thinks with a brain of 16 products. A stranger finds one with eight that does the same, and the agent, whose key nobody has, pays for it out of its own money and
/// answers the next letter with it.
#[test]
fn an_agent_pays_a_stranger_for_a_cheaper_brain() {
    on_a_nodes_stack(the_agent_pays_for_its_brain);
}

fn the_agent_pays_for_its_brain() {
    use panzk_zkvm::solana_squared::agent::BrainAsks;
    use panzk_zkvm::solana_squared::bounty_hunter::{Weights, supercompile_slbc_slrn};
    use solana_squared_node::wire::BrainWire;

    let start = Instant::now();
    let mut s = Sim::of(194);
    let step = |what: &str, s: &Sim| println!("{:>6.1?} {:>7} ms: {what}; {} batches", start.elapsed(), s.now, s.blocks().len());
    let [alice, patron, keeper] = [0, 1, 2].map(user);
    s.until("deposits are in", 200_000, |s| s.agree() && s.lamports(&patron) == 100 * SOL && s.lamports(&alice) == 100 * SOL);

    let read = |name: &str| std::fs::read(format!("{}/../panzk-zkvm/artifacts/agent_mind/{name}", env!("CARGO_MANIFEST_DIR"))).unwrap();
    let old = Brain::load(read("quote.slbc"), read("quote.slrn")).unwrap();
    let wire = |slbc: &[u8], slrn: &[u8]| BrainWire { slbc_hex: hex::encode(slbc), slrn_hex: hex::encode(slrn) };
    let asks = BrainAsks { reward: 1_000_000, weights: Weights::default() };
    let terms = Terms {
        least: FEE, reserve: SOL, epoch_cap: SOL / 2, epoch_slots: 1_000, bounty: FEE, room: 8, words: 16, lapse: 1_000, delay: 100, asset_caps: vec![], soon_vks: vec![], asks: Some(asks), beacon: network_beacon(&s),
    };
    let mind = Mind::Vk(old.digest());
    let a = Known { key: home(&terms, &mind, 0, None), terms: terms.clone() };
    act(&mut s, 0, "an agent with a brain of its own", |_| MempoolAction::AgentCreate {
        terms_hex: hex::encode(terms.to_bytes()), mind_hex: hex::encode(mind.to_bytes()), number: 0, brain: Some(wire(old.parts().0, old.parts().1)),
    });
    act(&mut s, 1, "its first money", |s| {
        let from = wide(&key_of(&address(&patron)));
        a.with(s, &patron, AgentAct::Fund { lamports: 2 * SOL }, &Move::Fund { from, lamports: 2 * SOL }, -(2 * SOL as i64), 1)
    });

    // Alice sells two lots, 300 and 500 at 40 lamports. A keeper proves what the agent thinks of it, and the agent owes her 32,000.
    let answers = |s: &mut Sim, number: u64| {
        act(s, 2, "a quote", |s| a.mail(s, &alice, &[5, 300, 500, 40], number));
        act(s, 3, "the cut", |_| a.alone(AgentAct::Cut, number + 1));
        let slot = a.now(s).cut.expect("a cut").slot;
        s.until("the draw", 120_000, |s| s.agree() && s.producer(0).head().unwrap().ledger.slot > slot);
        let _ = wait_opening(s, slot + 1);
        act(s, 4, "the episode", |s| a.crank(s, &keeper, FEE, number + 2));
        let now = a.now(s);
        let last = now.dues.last().unwrap();
        assert_eq!((last.to, last.lamports), (wide(&key_of(&address(&alice))), 32_000));
    };
    answers(&mut s, 10);
    step("the agent answered with its first brain", &s);

    // The stranger has the brain from the chain.
    let (finder, thief) = ([0x99; 32], [0x98; 32]);
    s.l1.airdrop(&finder, 10_000_000).unwrap();
    let (slbc, slrn) = old.parts();
    let up = supercompile_slbc_slrn(slbc, slrn, &asks.weights).unwrap().expect("one product for two");
    assert_eq!((up.before.mul_rows, up.after.mul_rows), (16, 8));
    let prize = u64::try_from((up.before.weigh(&asks.weights) - up.after.weigh(&asks.weights)) * u128::from(asks.reward)).unwrap();
    let offer = |finder: &[u8; 32], least: u64| {
        let certificate_hex = hex::encode(up.certificate(slbc, slrn, &[0x99; 32]));
        AgentAct::Improve { brain: wire(&up.slbc, &up.slrn), certificate_hex, finder_hex: hex::encode(finder), least }
    };
    for (what, why) in [(offer(&thief, 0), "another finder"), (offer(&finder, prize + 1), "can pay")] {
        let id = s.ask(PeerId::Producer(1), RpcRequest::SubmitAction { action: a.alone(what, 20) });
        s.until("an answer", 60_000, |s| s.replies.contains_key(&id));
        assert!(s.replies[&id].as_ref().unwrap_err().contains(why), "{:?}", s.replies[&id]);
    }
    let was = a.now(&s);
    act(&mut s, 1, "the better brain", |_| a.alone(offer(&finder, prize), 21));
    let now = a.now(&s);
    let new = Brain::load(up.slbc.clone(), up.slrn.clone()).unwrap();
    assert_eq!((&now.mind, now.treasury, now.spent), (&Mind::Vk(new.digest()), was.treasury - prize, was.spent + prize));
    assert!(now.treasury >= terms.reserve);
    step(&format!("a stranger put in a brain of {} products for {}, and has {prize} lamports", up.after.mul_rows, up.before.mul_rows), &s);

    // Whoever asks for the prize again finds the brain in force already.
    let id = s.ask(PeerId::Producer(3), RpcRequest::SubmitAction { action: a.alone(offer(&finder, 0), 22) });
    s.until("an answer", 60_000, |s| s.replies.contains_key(&id));
    assert!(s.replies[&id].as_ref().unwrap_err().contains("other circuits"));
    answers(&mut s, 30);
    assert_eq!((a.now(&s).mind, a.now(&s).episode), (Mind::Vk(new.digest()), 2));
    step("the agent answered with the better one", &s);
    let v = s.producer(0).head().unwrap().ledger.get(&a.key).unwrap().as_vk().unwrap().clone();
    assert_eq!(net(&v.port, NATIVE) as u128, a.now(&s).held());
    let seq = s.blocks().len() as u64;
    s.until("all of it on L1", 200_000, |s| s.settled() >= seq);
    // Anybody claims it for the finder, with what the served batches say that they pay.
    let light = PeerId::LightClient(0);
    let mut served = BTreeMap::new();
    for n in 0..s.settled() {
        // The light client has a batch some time after the producers do.
        let v = (0..200)
            .find_map(|_| {
                let id = s.ask(light, RpcRequest::GetBatch { seq: n });
                s.until("an answer", 60_000, |s| s.replies.contains_key(&id));
                let v = s.replies[&id].clone().ok();
                if v.is_none() {
                    let later = s.now + 200;
                    s.until("some time later", 60_000, |s| s.now >= later);
                }
                v
            })
            .expect("a served batch");
        let bytes = |k: &str| hex::decode(v[k].as_str().unwrap()).unwrap();
        served.insert(n, (read_header(&bytes("header_hex")).unwrap(), flows_of(&bytes("data_hex")).unwrap().1));
    }
    let paying: Vec<u64> = served.iter().filter(|(_, b)| !b.1.is_empty()).map(|(n, _)| *n).collect();
    assert_eq!((paying.len(), served[&paying[0]].1.iter().map(|e| (e.recipient, e.lamports())).collect::<Vec<_>>()), (1, vec![(finder, prize)]));
    let all = s.l1.settled_with(paying[0], |n| Ok(served[&n].clone())).unwrap().expect("a payment that waits");
    s.l1.execute_action(&L1Action::ClaimExit { first: all.first, index: all.own.start, exits: all.exits }).unwrap();
    assert_eq!(s.l1.balance(&finder).unwrap(), 10_000_000 + prize, "the finder has the prize on L1");
    assert_eq!(s.l1.balance(&thief).unwrap(), 0);
}

/// A proof-settled 5-producer Samasika network (`L1ExecutionKind::in_room`) generates
/// `GenesisAgentConfig::proved`, `agent_shape_hex`, and `agent_beacon` cleanly via
/// `generate_cluster_configs` and admits a proof-discharged `SovereignBook` reflex agent.
#[test]
fn a_proved_networks_genesis_agent_config_and_beacon_work_without_committee_fast_path() {
    let dir = tempfile::tempdir().unwrap();
    let o = KeygenOptions {
        execution: solana_squared_node::config::L1ExecutionKind::in_room(solana_squared_node::cli::ROOM),
        lease_slots: 100,
        max_seqs: 32,
        provers: 1,
        producers: STAKES.to_vec(),
        seats: 5,
        slot_len: SLOT,
        agent_lamports: DESK_LAMPORTS,
        ..KeygenOptions::new(dir.path().join("net"))
    };
    let made = generate_cluster_configs(&o).unwrap();
    assert!(made.manifest.takes_agents().unwrap());
    assert!(made.manifest.agent_shape().unwrap().is_some());
    assert!(made.manifest.agent_beacon.is_some());
    let g = made.manifest.genesis_agent.as_ref().expect("proved genesis agent");
    assert!(!g.shape_hex.is_empty());
    let (_, kept) = g.first().unwrap();
    assert!(panzk_zkvm::solana_squared::agent::book::provable(&kept.terms, &kept.agent.mind).is_ok());
}
