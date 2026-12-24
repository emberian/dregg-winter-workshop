// SPDX-License-Identifier: AGPL-3.0-or-later
//! An agent that nobody has the key of, on the chain of five producers: Alice writes to it, strangers run it for the letters' fees, and it pays her out of its own money.

use panzk_zkvm::solana_squared::agent::brain::letter;
use panzk_zkvm::solana_squared::agent::{Agent, Brain, Host, Letter, Mind, Move, Terms};
use solana_squared_node::agent::{answers, home, word};
use solana_squared_node::wire::{AgentAct, AgentParty};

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

    /// The agent as producer `i` has it, with the draw that its episode waited for.
    fn at(&self, s: &Sim, i: u32) -> (Agent, Option<Root>) {
        let kept = &s.producer(i).head().unwrap().agents[&self.key];
        (kept.agent.clone(), kept.draw)
    }

    fn now(&self, s: &Sim) -> Agent {
        self.at(s, 0).0
    }

    /// A move that needs nobody's word.
    fn alone(&self, what: AgentAct, number: u64) -> MempoolAction {
        MempoolAction::AgentMove { address_hex: self.address_hex(), what, number, with: None }
    }

    /// `action` with the account of `u`, which gains `lamports` by it.
    fn with(&self, s: &Sim, u: &SigningKey, what: AgentAct, action: &Move, lamports: i64, number: u64) -> MempoolAction {
        let (n, account) = (s.producer(0), key_of(&address(u)));
        let slot = n.head().unwrap().ledger.slot + 1;
        let vk = vk_of(&VkDesc::Signer(address(u)));
        let m = word(&n.env().inst, &self.key, &self.now(s), action, number, &account, lamports, (PLAIN, s.account(u).nonce, slot), vk).unwrap();
        let auth_hex = hex::encode(u.sign(&wide(&m)).to_bytes());
        let with = Some(AgentParty { account, new_commitment: PLAIN, auth_hex, signer_pubkey_hex: Some(hex::encode(address(u))) });
        MempoolAction::AgentMove { address_hex: self.address_hex(), what, number, with }
    }

    fn mail(&self, s: &Sim, u: &SigningKey, words: &[u64], number: u64) -> MempoolAction {
        let l = Letter { sender: wide(&key_of(&address(u))), words: words.to_vec(), fee: FEE };
        self.with(s, u, AgentAct::Mail { words: words.to_vec(), fee: FEE }, &Move::Mail(l), -(FEE as i64), number)
    }

    fn crank(&self, s: &Sim, u: &SigningKey, reward: u64, number: u64) -> MempoolAction {
        self.with(s, u, AgentAct::Crank { shown_hex: None }, &Move::Crank { keeper: wide(&key_of(&address(u))), shown: None }, reward as i64, number)
    }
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
    let start = Instant::now();
    let mut s = Sim::of(192);
    let step = |what: &str, s: &Sim| println!("{:>6.1?} {:>7} ms: {what}; {} batches", start.elapsed(), s.now, s.blocks().len());
    let [alice, patron, first, second] = [0, 1, 2, 3].map(user);
    s.until("deposits are in", 200_000, |s| s.agree() && s.lamports(&patron) == 100 * SOL && s.lamports(&alice) == 100 * SOL);

    // Half of the letters are paid what they ask.
    let terms = Terms { least: FEE, reserve: SOL, epoch_cap: SOL, epoch_slots: 1_000, bounty: FEE, room: 8, words: 8, lapse: 1_000, delay: 100 };
    let mind = answers(128, 1_000);
    let a = Known { terms, key: home(&terms, &mind, 0) };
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

    // What the episode comes to, by anybody's own reckoning from the chain of blocks: the block after the cut's draws for it, and no other.
    let after = s.blocks().iter().find(|b| b.seq + 1 == cut.slot + 1).expect("the block after the cut").header.summary.last_vrf_out;
    let host = Host { draws: [(cut.slot + 1, wide(&after))].into(), ..Host::default() };
    let before = a.now(&s);
    let (_, o) = before.episode(&terms, &wide(&a.key), cut.slot + 2, &host, None).unwrap();
    let wins = o.seed[0] < 128;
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

/// An agent whose mind is a network that nobody but the producer who was asked runs: the others check its proof. The network likes a kind letter that asks for more than the agent may spend, and the terms hold.
#[test]
fn five_producers_check_what_a_network_thought() {
    let start = Instant::now();
    let mut s = Sim::of(193);
    let step = |what: &str, s: &Sim| println!("{:>6.1?} {:>7} ms: {what}; {} batches", start.elapsed(), s.now, s.blocks().len());
    let [alice, bob, keeper] = [0, 1, 2].map(user);
    s.until("deposits are in", 200_000, |s| s.agree() && s.lamports(&bob) == 100 * SOL && s.lamports(&alice) == 100 * SOL);
    let terms = Terms { least: FEE, reserve: SOL, epoch_cap: SOL / 2, epoch_slots: 1_000, bounty: FEE, room: 8, words: 16, lapse: 1_000, delay: 100 };
    let mind = Mind::Vk(Brain::letters().digest());
    let a = Known { terms, key: home(&terms, &mind, 7) };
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
