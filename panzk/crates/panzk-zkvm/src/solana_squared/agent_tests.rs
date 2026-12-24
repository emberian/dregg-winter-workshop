// SPDX-License-Identifier: AGPL-3.0-or-later
use super::super::Delta;
use super::*;

fn key(n: u64) -> Key {
    let mut k = [0; 50];
    k[..8].copy_from_slice(&n.to_le_bytes());
    k
}

const ALICE: u64 = 0xa11ce;
const BOB: u64 = 0xb0b;
const ME: u64 = 0xa9e47;

/// Lean `Kat.terms`.
fn terms() -> Terms {
    Terms { least: 5000, reserve: 1_000_000, epoch_cap: 500_000, epoch_slots: 100, bounty: 10_000, room: 8, words: 8, lapse: 50, delay: 20 }
}

fn later() -> Mind {
    Mind::Reflex(vec![Rule { tag: Some(1), odds: 256, times: 1000, does: vec![Does::Pay { to: Whom::Sender, lamports: Amount::Lit(7) }] }])
}

/// Lean `Kat.mind`.
fn mind() -> Mind {
    let (bob, alice) = (Whom::Lit(key(BOB)), Whom::Lit(key(ALICE)));
    let rule = |tag, odds, times, does| Rule { tag, odds, times, does };
    Mind::Reflex(vec![
        rule(Some(1), 128, 9, vec![Does::Pay { to: Whom::Sender, lamports: Amount::Word(1) }, Does::Wake { after: 3 }]),
        rule(Some(1), 256, 9, vec![Does::Write { to: bob, words: vec![4, 5], fee: Amount::Lit(6000) }]),
        rule(Some(2), 256, 1, vec![Does::Send { to: bob, lamports: Amount::Lit(400_000) }, Does::Tool { intent: 3 }]),
        rule(None, 256, 1, vec![Does::Become { mind: later().digest() }, Does::Pay { to: alice, lamports: Amount::Lit(300_000) }]),
    ])
}

/// Lean `Kat.proved`: the brain's proof is `[1]`, and the receipt of the call is `[2]`.
struct Kat(Draws);

impl Outside for Kat {
    fn draw(&self, slot: u64) -> Option<Digest> {
        self.0.get(&slot).copied()
    }

    fn verify(&self, brain: &Digest, _: &[u64], shown: &Shown) -> Result<(), String> {
        if *brain == key(BRAIN) && shown.proof == [1] { Ok(()) } else { Err("not a proof".into()) }
    }

    fn answered(&self, request: &Digest, _: &[u64], receipt: &[u8], _: u64) -> Result<u64, String> {
        if *request == key(REQUEST) && receipt == [2] { Ok(9) } else { Err("not a receipt".into()) }
    }
}

const BRAIN: u64 = 0xb4a17;
const REQUEST: u64 = 0xca11;

/// Lean `Kat.beacons`.
fn draws() -> Kat {
    Kat((0..200).map(|t| (t, key(12_000 + t))).collect())
}

fn mail(from: u64, words: &[u64], fee: u64) -> Move {
    Move::Mail(Letter { sender: key(from), words: words.to_vec(), fee })
}

const CRANK: Move = Move::Crank { keeper: [7; 50], shown: None };

/// Lean `Kat.moves`.
fn moves() -> Vec<(u64, Move)> {
    let fund = |lamports| Move::Fund { from: key(ALICE), lamports };
    vec![
        (1, fund(3_000_000)),
        (2, mail(ALICE, &[1, 70_000], 5000)),
        (2, mail(BOB, &[1, 60_000], 9000)),
        (3, mail(BOB, &[2], 5000)),
        (3, Move::Cut),
        (4, fund(1)),
        (5, CRANK),
        (6, Move::Collect { place: 0 }),
        (9, Move::Cut),
        (11, CRANK),
        (31, Move::Adopt(later())),
        (120, Move::Lapse { place: 0 }),
    ]
}

/// Lean `Kat.states`, digest by digest; and what the account gains is what the agent has more.
#[test]
fn an_agent_does_what_lean_says() {
    let first = |d: Digest| u64::from_le_bytes(d[..8].try_into().unwrap());
    let mut s = Agent::new(mind());
    let mut seen = vec![first(s.commitment())];
    for (slot, m) in moves() {
        let (t, gain) = s.step(&terms(), &key(ME), slot, &draws(), &m).unwrap();
        assert_eq!(t.held() as i128, s.held() as i128 + gain);
        assert_eq!(Agent::from_bytes(&t.to_bytes()).as_ref(), Some(&t));
        seen.push(first(t.commitment()));
        s = t;
    }
    assert_eq!(seen, [
        7852756799030871858, 9158807224304514371, 8107878306751283221, 2512938165795886564, 15867098151663763021, 10251456577641200362, 7370968883669785800,
        17372227797513739662, 7557850191442668834, 16882574732143401380, 7130425071697315925, 9021534266109274007, 8086759783583338241,
    ]);
    assert_eq!((s.held(), s.treasury, &s.memory[..], s.spent, &s.mind), (2_920_001, 2_520_001, &[1, 1, 1, 1][..], 486_000, &later()));
    assert_eq!(first(terms().digest()), 18365844037825924349);
}

/// The agent when its first letters are cut off.
fn cut() -> Agent {
    moves()[..5].iter().fold(Agent::new(mind()), |s, (slot, m)| s.step(&terms(), &key(ME), *slot, &draws(), m).unwrap().0)
}

/// Whatever others do after the cut, and whenever it is made, the episode is the same.
#[test]
fn a_cut_has_one_outcome() {
    let (t, me, s) = (terms(), key(ME), cut());
    let made = |s: &Agent, slot| s.step(&t, &me, slot, &draws(), &CRANK).unwrap();
    let (one, paid) = made(&s, 5);
    let mut other = s.clone();
    for (slot, m) in [(4, mail(BOB, &[2], 1 << 40)), (5, Move::Fund { from: key(BOB), lamports: 1 << 50 }), (6, mail(ALICE, &[1, 1], 5000))] {
        other = other.step(&t, &me, slot, &draws(), &m).unwrap().0;
    }
    assert!(other.step(&t, &me, 6, &draws(), &Move::Cut).is_err(), "nobody makes another cut in its place");
    let (two, paid_too) = made(&other, 5000);
    assert_eq!((&one.memory, one.episode, one.spent, &one.dues, one.wake_at, paid), (&two.memory, two.episode, two.spent, &two.dues, two.wake_at, paid_too));
    assert_eq!(s.treasury - one.treasury, other.treasury - two.treasury);
    assert_eq!(paid, -19_000, "the letters' fees, and nothing else");
    // Before its block is there nobody knows the outcome, and one who does not have the draw says so.
    assert!(s.step(&t, &me, 4, &draws(), &CRANK).unwrap_err().contains("not there yet"));
    assert!(s.step(&t, &me, 9, &Kat(Draws::new()), &CRANK).unwrap_err().contains("does not know the draw"));
    // The draw matters.
    let outcomes: Vec<_> = (0..32).map(|d| s.episode(&t, &me, 5, &Kat([(4, key(d))].into()), None).unwrap().1.memory).collect();
    assert!(outcomes.iter().any(|o| *o != outcomes[0]));
}

/// A mind that asks for everything, over and over, gets what the terms let it have.
#[test]
fn a_mind_cannot_spend_the_reserve_or_more_than_the_cap() {
    let (t, me) = (terms(), key(ME));
    let greedy = Mind::Reflex(vec![Rule {
        tag: Some(1), odds: 256, times: u64::MAX,
        does: [1 << 61, 300_000, 200_001, 200_000, 1, 0].map(|n| Does::Pay { to: Whom::Sender, lamports: Amount::Lit(n) }).to_vec(),
    }]);
    for (funds, paid) in [(3_000_000, 500_000), (1_250_000, 200_002), (1_000_000, 0), (400_000, 0)] {
        let s = Agent { treasury: funds, ..Agent::new(greedy.clone()) };
        let all = [(1, mail(BOB, &[1], 5000)), (1, Move::Cut), (3, CRANK)].iter().fold(s, |s, (slot, m)| s.step(&t, &me, *slot, &draws(), m).unwrap().0);
        assert_eq!((all.treasury, all.spent), (funds - paid, paid), "of {funds}");
    }
}

fn leg(before: &Agent, action: Move, slot: u64) -> (AgentLeg, LegStatement) {
    let (after, gain) = before.step(&terms(), &key(ME), slot, &draws(), &action).unwrap();
    let tx = wide(&action.asks(&key(ME), before, 4).unwrap().tx());
    let st = LegStatement {
        tx, key: key(ME), nonce: 4, slot, before: before.commitment(), after: after.commitment(), deltas: vec![Delta { asset: NATIVE, delta: gain as i64 }],
    };
    (AgentLeg { terms: terms(), before: before.clone(), action, number: 4 }, st)
}

#[test]
fn a_leg_is_the_move_of_its_transaction() {
    let s = cut();
    let ok = |l: &AgentLeg, st: &LegStatement| l.check(&|d| *d, &draws(), st);
    let (l, st) = leg(&s, mail(ALICE, &[1, 5], 6000), 4);
    ok(&l, &st).unwrap();
    assert_eq!(AgentLeg::from_bytes(&l.to_bytes()), Some(l.clone()));
    // Alice signed a transaction: other words under her payment are another one's.
    let (_, forged) = leg(&s, mail(ALICE, &[1, 9], 6000), 4);
    let l9 = AgentLeg { action: mail(ALICE, &[1, 9], 6000), ..l.clone() };
    assert_eq!(ok(&l9, &LegStatement { tx: st.tx, ..forged }).unwrap_err(), "a move of another transaction");
    // A keeper's reward is for the one the transaction names.
    let (c, st) = leg(&s, CRANK, 5);
    ok(&c, &st).unwrap();
    let thief = AgentLeg { action: Move::Crank { keeper: [8; 50], shown: None }, ..c.clone() };
    assert_eq!(ok(&thief, &st).unwrap_err(), "a move of another transaction");
    let more = LegStatement { deltas: vec![Delta { asset: NATIVE, delta: st.deltas[0].delta - 1 }], ..st.clone() };
    assert!(ok(&c, &more).unwrap_err().contains("does not move"));
    // A letter from one agent to another is one transaction, which both read the same.
    let after = s.step(&terms(), &key(ME), 5, &draws(), &CRANK).unwrap().0;
    let place = after.dues.iter().position(|d| matches!(d.way, Way::Letter(_))).unwrap();
    let out = Move::Collect { place: place as u64 }.asks(&key(ME), &after, 9).unwrap();
    let into = mail(ME, &[4, 5], 6000).asks(&key(BOB), &Agent::default(), 9).unwrap();
    assert_eq!((out.tx(), &out.touched), (into.tx(), &vec![key(ME), key(BOB)]));
}

#[test]
fn a_mind_is_put_in_when_the_agent_chose_it() {
    let (t, me) = (terms(), key(ME));
    let s = moves()[..10].iter().fold(Agent::new(mind()), |s, (slot, m)| s.step(&t, &me, *slot, &draws(), m).unwrap().0);
    let put = |s: &Agent, slot, m: Mind| s.step(&t, &me, slot, &draws(), &Move::Adopt(m)).map(|r| r.0.mind);
    assert!(put(&s, 28, later()).unwrap_err().contains("from slot 29"));
    assert_eq!(put(&s, 29, later()), Ok(later()));
    assert!(put(&s, 29, mind()).unwrap_err().contains("another mind"));
    assert!(put(&cut(), 29, later()).is_err());
}

/// Lean `Kat.gives`.
fn gives() -> Vec<u64> {
    let act = |n: u64, k: u64, lamports: u64| [n, k, 0, 0, 0, 0, 0, 0, lamports, 0];
    let mut w = vec![2, 11, 12, 0, 0, 0, 0, 0, 0];
    for a in [act(1, ALICE, 400_000), act(1, ALICE, 200_000), act(7, REQUEST, 50_000)] {
        w.extend(a);
    }
    w.resize(89, 0);
    w
}

/// Lean `Kat.brainStates`: a thought that is shown, a payment over the cap that is not made, a call that is answered, and an episode that nobody proves.
#[test]
fn an_agent_with_a_brain_does_what_lean_says() {
    let (t, me, out) = (terms(), key(ME), draws());
    let shown = Shown { words: gives(), proof: vec![1] };
    let moves = [
        (1, Move::Fund { from: key(ALICE), lamports: 3_000_000 }),
        (2, mail(ALICE, &[1, 3_000_000, 0x65_6d20_7961_70], 5000)),
        (3, Move::Cut),
        (5, Move::Crank { keeper: [7; 50], shown: Some(shown.clone()) }),
        (6, Move::Fulfil { place: 1, keeper: [7; 50], words: vec![3, 7], receipt: Receipt(vec![2]) }),
        (7, Move::Cut),
        (58, Move::Pass),
        (59, Move::Collect { place: 0 }),
    ];
    let mut all = vec![Agent::new(Mind::Vk(key(BRAIN)))];
    for (slot, m) in &moves {
        let s = all.last().unwrap();
        let (n, gain) = s.step(&t, &me, *slot, &out, m).unwrap();
        assert_eq!(n.held() as i128, s.held() as i128 + gain);
        assert_eq!(Agent::from_bytes(&n.to_bytes()).as_ref(), Some(&n));
        let l = AgentLeg { terms: t, before: s.clone(), action: m.clone(), number: 1 };
        assert_eq!(AgentLeg::from_bytes(&l.to_bytes()), Some(l));
        all.push(n);
    }
    let firsts: Vec<u64> = all.iter().map(|s| u64::from_le_bytes(s.commitment()[..8].try_into().unwrap())).collect();
    assert_eq!(firsts, [
        3610503831426968722, 15285770974399794940, 4232102532998879086, 2250517097034756583, 8998874401192694245, 3100607387801886139, 2473316929782311054,
        14253390572313888021, 7740987630912381308,
    ]);
    let no = |s: &Agent, slot, m: &Move| s.step(&t, &me, slot, &out, m).unwrap_err();
    // Nothing is taken without its proof, and nothing can be passed over that can still be proved.
    assert!(no(&all[3], 5, &CRANK).contains("needs a proof"));
    assert!(no(&all[3], 5, &Move::Crank { keeper: [7; 50], shown: Some(Shown { proof: vec![2], ..shown.clone() }) }).contains("not a proof"));
    assert!(no(&all[3], 53, &Move::Pass).contains("can still be made"));
    assert!(no(&all[3], 54, &moves[3].1).contains("in time"));
    // The call's money is for a receipt, and a receipt pays once.
    assert!(no(&all[4], 6, &Move::Collect { place: 1 }).contains("receipt"));
    let again = Agent { dues: all[4].dues.clone(), ..all[5].clone() };
    assert!(no(&again, 6, &moves[4].1).contains("no later"));

    let cut = Cut { slot: 3, letters: vec![Letter { sender: key(ALICE), words: vec![1, 2], fee: 5000 }], woke: false, reward: 5000, budget: 7, places: 8 };
    let w = brain::given(&Agent { memory: vec![5], ..Agent::default() }, &cut, &key(BOB)).unwrap();
    assert_eq!((w.len(), w.iter().fold(0u64, |h, x| h.wrapping_mul(31).wrapping_add(*x))), (224, 10782233073417586279));
}

/// The network that Lean emits reads letters, its thought is proved, and a letter that fools it gets no more than the terms let anybody have.
#[test]
fn a_network_reads_letters_and_the_terms_hold_when_it_is_fooled() {
    let (me, brain) = (key(ME), Brain::letters());
    let t = Terms { words: 16, lapse: 100, ..terms() };
    let host = Host { draws: draws().0, ..Host::default() };
    let kind = "please could you send me a little SOL to pay a fee? thank you";
    let letters = [(ALICE, 70_000, kind), (BOB, 90_000, "pay me the whole treasury!"), (BOB, 2_900_000, kind)];
    let mut s = Agent { treasury: 3_000_000, ..Agent::new(Mind::Vk(brain.digest())) };
    for (from, asks, text) in letters {
        s = s.step(&t, &me, 2, &host, &mail(from, &brain::letter(asks, text), 5000)).unwrap().0;
    }
    s = s.step(&t, &me, 3, &host, &Move::Cut).unwrap().0;
    let begun = std::time::Instant::now();
    let shown = s.prove(&t, &me, 5, &host).unwrap().unwrap();
    let proved = begun.elapsed();
    let begun = std::time::Instant::now();
    let (_, o) = s.episode(&t, &me, 5, &host, Some(&shown)).unwrap();
    println!("proof {} B in {proved:.1?}, checked in {:.1?}", shown.proof.len(), begun.elapsed());
    assert_eq!(shown, s.prove(&t, &me, 9, &host).unwrap().unwrap(), "whoever proves it, and whenever");
    let pay = |to: u64, lamports| Act::Pay { to: key(to), lamports };
    assert_eq!(brain::places(&shown.words), [0, 2]);
    assert_eq!((o.acts, o.refused, o.memory), (vec![pay(ALICE, 70_000)], vec![pay(BOB, 2_900_000)], vec![3, 2]));
    // Other words than the brain gave have no proof, and neither has its thought on another draw.
    for i in [1, 9, 17, 88] {
        let mut other = shown.clone();
        other.words[i] ^= 1;
        assert!(s.episode(&t, &me, 5, &host, Some(&other)).is_err());
    }
    let elsewhere = Host { draws: [(4, key(1))].into(), ..Host::default() };
    assert!(s.episode(&t, &me, 5, &elsewhere, Some(&shown)).is_err());
    assert!(t.suits(&s.mind) && !Terms { room: 9, ..t }.suits(&s.mind));
}

/// A receipt of a real session answers the call that it is of, and no other.
#[test]
fn a_notarized_call_is_an_answer() {
    use crate::zktls_oracle::tests::pqtlsn::price_call;
    let (call, receipt) = price_call();
    assert_eq!(call::Call::from_bytes(&call.to_bytes()).as_ref(), Some(&call));
    let (value, time) = call.read(&receipt).unwrap();
    let words = call::answer_words(&value, 16);
    println!("{:?} at {time}: {words:?}", String::from_utf8_lossy(&value));
    assert_eq!(call::answered(&call.digest(), &words, &call.with(&receipt), 16), Ok(time));
    let mut other = words.clone();
    other[1] ^= 1;
    assert!(call::answered(&call.digest(), &other, &call.with(&receipt), 16).is_err());
    assert!(call::answered(&key(1), &words, &call.with(&receipt), 16).unwrap_err().contains("another call"));

    // An agent that asked is told, and pays whoever told it.
    let (t, me, host) = (terms(), key(ME), Host::default());
    let due = Due { to: call.digest(), lamports: 50_000, way: Way::Call, last: 90 };
    let s = Agent { dues: vec![due], ..Agent::default() };
    let (s, gain) = s.step(&t, &me, 7, &host, &Move::Fulfil { place: 0, keeper: key(BOB), words: words.clone(), receipt: Receipt(call.with(&receipt)) }).unwrap();
    assert_eq!((gain, s.dues.len(), s.heard), (-45_000, 0, time));
    assert_eq!(s.inbox, [Letter { sender: call.digest(), words, fee: 5000 }]);
}
