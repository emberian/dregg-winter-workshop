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

/// Lean `Kat.terms`: asset 7 has a reserve of 120 and a cap of 1,000 an epoch, and promises are under one key.
fn terms() -> Terms {
    Terms {
        least: 5000, reserve: 1_000_000, epoch_cap: 500_000, epoch_slots: 100, bounty: 10_000, room: 8, words: 8, lapse: 50, delay: 20,
        asset_caps: vec![AssetCap { asset: 7, reserve: 120, epoch_cap: 1000 }], soon_vks: vec![gate_vk()], asks: None,
    }
}

/// Lean `Kat.gateVk`: the key of `Kat.policyVk` over `Kat.policyTables`.
fn gate_vk() -> Digest {
    let outputs = [
        MembraneExpr::bin_op(WordLcnfBinOp::Add64, MembraneExpr::HiddenState(0), MembraneExpr::Const64(5)),
        MembraneExpr::LutLookup { table_id: 0, idx: Box::new(MembraneExpr::Hole(0)) },
    ];
    residual_mosaic_vk_digest_of(1, 1, 1, 1, &[vec![3, 9]], &outputs)
}

fn words4(w: [u64; 4]) -> [u8; 32] {
    let mut b = w.iter().flat_map(|w| w.to_le_bytes());
    std::array::from_fn(|_| b.next().unwrap())
}

/// Lean `Kat.stranger` (`Soonvar.Kat.sampleHeader`): a promise under a key that the terms do not have.
fn stranger() -> SoonPortHeader {
    SoonPortHeader {
        soon_id: 42, mode: PipelineMode::CalleeTarget, constraint_book_vk: std::array::from_fn(|i| i as u8),
        full_membrane_root: crate::soonvar::full_membrane_stack_root(&[11, 22, 33]), open_era: 100, expiry_era: 500,
        stapled_value_digest: words4([0x101, 0x102, 0x103, 0x104]), lattice_bound_digest: words4([0x201, 0x202, 0x203, 0x204]),
    }
}

/// Lean `Kat.promise`.
fn promise() -> SoonPortHeader {
    SoonPortHeader { constraint_book_vk: gate_vk(), ..stranger() }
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
        rule(Some(2), 256, 1, vec![Does::Send { to: bob, lamports: Amount::Lit(400_000) }, Does::Soon(promise()), Does::Soon(stranger())]),
        rule(None, 256, 1, vec![Does::Become { mind: later().digest() }, Does::Pay { to: alice, lamports: Amount::Lit(300_000) }]),
        rule(Some(3), 256, 9, vec![
            Does::PayVec { to: Whom::Sender, deltas: vec![(7, Amount::Lit(600))] },
            Does::PayVec { to: bob, deltas: vec![(7, Amount::Lit(600))] },
            Does::PayVec { to: bob, deltas: vec![(8, Amount::Lit(1))] },
            Does::PayVec { to: bob, deltas: vec![(7, Amount::Word(1)), (7, Amount::Lit(100))] },
        ]),
    ])
}

const KEEPER: Key = [7; 50];

/// Lean `Kat.proved` and `Kat.answered`: the brain's proof is `[1]`, and a receipt says what the function has for it.
struct Kat(Draws, fn(&[u8]) -> Option<Answer>);

/// Lean `Kat.proved`: the receipt of the one call is `[2]`.
fn one_call(receipt: &[u8]) -> Option<Answer> {
    (receipt == [2]).then(|| Answer { request: key(REQUEST), ask: Ask { episode: 0, place: 1 }, keeper: KEEPER, words: vec![3, 7] })
}

/// Lean `Kat.answered`: the receipt `[n]` is of the call number `n`, two to an episode.
fn two_an_episode(receipt: &[u8]) -> Option<Answer> {
    let &[n] = receipt else { return None };
    let n = u64::from(n);
    Some(Answer { request: key(REQUEST), ask: Ask { episode: n / 2, place: n % 2 }, keeper: KEEPER, words: std::iter::once(n).chain(1..9).collect() })
}

impl Outside for Kat {
    fn draw(&self, slot: u64) -> Option<Digest> {
        self.0.get(&slot).copied()
    }

    fn verify(&self, brain: &Digest, _: &[u64], shown: &Shown) -> Result<(), String> {
        if *brain == key(BRAIN) && shown.proof == [1] { Ok(()) } else { Err("not a proof".into()) }
    }

    fn brain(&self, _: &Digest) -> Option<&Brain> {
        None
    }

    fn answered(&self, _: &Key, receipt: &[u8]) -> Result<Answer, String> {
        (self.1)(receipt).ok_or("not a receipt".into())
    }
}

const BRAIN: u64 = 0xb4a17;
const REQUEST: u64 = 0xca11;

/// Lean `Kat.beacons`.
fn draws() -> Kat {
    Kat((0..200).map(|t| (t, key(12_000 + t))).collect(), one_call)
}

fn mail(from: u64, words: &[u64], fee: u64) -> Move {
    Move::Mail(Letter { sender: key(from), words: words.to_vec(), fee })
}

const CRANK: Move = Move::Crank { keeper: KEEPER, shown: None };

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
        8710041778485480405, 2014366778518855054, 15420458139529685799, 16000400510432404634, 3411680579036992577, 5710364244368431309, 11045401854353982516,
        14669834958267897874, 8760930509934669470, 1698526884150728137, 9011742768995408440, 7698001577813242839, 3633587634641947753,
    ]);
    assert_eq!((s.held(), s.treasury, &s.memory[..], s.spent, &s.mind), (2_920_001, 2_520_001, &[1, 1, 1, 1][..], 486_000, &later()));
    assert_eq!(first(terms().digest()), 6953253260858767776);
    let pays = Terms { asks: Some(BrainAsks { reward: 1_000, weights: Weights { mul: 16, and: 4, shifted: 1, shout: 8 } }), ..terms() };
    assert_eq!(first(pays.digest()), 18323204086381683024);
    assert_eq!(first(gate_vk()), 2088683463576640530);
}

/// The first episode of Lean `Kat.states` makes the promise under the key in the terms, and not the stranger's; under terms without the key it makes neither.
#[test]
fn a_promise_is_made_under_a_key_of_the_terms() {
    let (t, me, s) = (terms(), key(ME), cut());
    let (_, o) = s.episode(&t, &me, 5, &draws(), None).unwrap();
    assert!(o.acts.contains(&Act::Soon(promise())));
    assert_eq!(o.refused, [Act::Soon(stranger())]);
    let (_, o) = s.episode(&Terms { soon_vks: vec![], ..t }, &me, 5, &draws(), None).unwrap();
    assert!(!o.acts.iter().any(|a| matches!(a, Act::Soon(_))));
    assert!(o.refused.contains(&Act::Soon(promise())) && o.refused.contains(&Act::Soon(stranger())));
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
    assert!(s.step(&t, &me, 9, &Kat(Draws::new(), one_call), &CRANK).unwrap_err().contains("does not know the draw"));
    // The draw matters.
    let outcomes: Vec<_> = (0..32).map(|d| s.episode(&t, &me, 5, &Kat([(4, key(d))].into(), one_call), None).unwrap().1.memory).collect();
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
    (AgentLeg { receiver: None, terms: terms(), before: before.clone(), action, number: 4 }, st)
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

#[test]
fn floor_and_adoption_check_suitability_and_a_brain_reads_eight_counters() {
    use super::super::Backend;
    use super::super::evidence::{Form, Proof, StepChain, Stripped, Verifier, VkDesc, World};
    let chain = StepChain { id: key(1), solana: None, floors: None, profile: dsig_binfield::BinZkProfile::Everyday80 };
    let world = World::default();
    let verifier = Verifier::of(&world, Form::Step(&chain), Stripped::Refuse);
    let brain = Mind::Vk(key(BRAIN));
    let t = Terms { words: 16, ..terms() };
    let floor = |terms: &Terms, mind: &Mind| {
        let p = Proof::Floor { desc: VkDesc::Agent(terms.clone(), mind.clone()), admission: None };
        verifier.floor(&wide(&short(&terms.floor_digest())), &wide(&short(&terms.digest())), Some(&p))
    };
    let Mind::Reflex(rules) = later() else { unreachable!() };
    let mut s = Agent::new(Mind::Reflex(vec![rules[0].clone(); 16]));
    s.next = Some((brain.digest(), 5));
    let adopt = |s: &Agent, t: &Terms| s.step(t, &key(ME), 5, &draws(), &Move::Adopt(brain.clone()));
    let bad = Terms { lapse: LEAST_TO_PROVE - 1, ..t.clone() };
    assert!(floor(&t, &brain) && !floor(&bad, &brain) && !floor(&terms(), &s.mind));
    assert!(adopt(&s, &bad).is_err());
    for len in 9..=16 {
        s.memory = (1..=len).collect();
        let (mut after, _) = adopt(&s, &t).unwrap();
        let cut = cut().cut.unwrap();
        let prompt = brain::given(&after, &cut, &key(1)).unwrap();
        after.memory.truncate(8);
        assert_eq!(prompt, brain::given(&after, &cut, &key(1)).unwrap());
    }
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
        (5, Move::Crank { keeper: KEEPER, shown: Some(shown.clone()) }),
        (6, Move::Fulfil { keeper: KEEPER, receipt: Receipt(vec![2]) }),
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
        let l = AgentLeg { receiver: None, terms: t.clone(), before: s.clone(), action: m.clone(), number: 1 };
        assert_eq!(AgentLeg::from_bytes(&l.to_bytes()), Some(l));
        all.push(n);
    }
    let firsts: Vec<u64> = all.iter().map(|s| u64::from_le_bytes(s.commitment()[..8].try_into().unwrap())).collect();
    assert_eq!(firsts, [
        14728500411291221409, 3963342862860318955, 14039740066321070013, 14927620741963608020, 945027380999116532, 12497554850727073292, 2090489074261511490,
        6397604434025079592, 17730166211583432079,
    ]);
    let no = |s: &Agent, slot, m: &Move| s.step(&t, &me, slot, &out, m).unwrap_err();
    // Nothing is taken without its proof, and nothing can be passed over that can still be proved.
    assert!(no(&all[3], 5, &CRANK).contains("needs a proof"));
    assert!(no(&all[3], 5, &Move::Crank { keeper: KEEPER, shown: Some(Shown { proof: vec![2], ..shown.clone() }) }).contains("not a proof"));
    assert!(no(&all[3], 53, &Move::Pass).contains("can still be made"));
    assert!(no(&all[3], 54, &moves[3].1).contains("in time"));
    // The call's money is for a receipt.
    assert!(no(&all[4], 6, &Move::Collect { place: 1 }).contains("receipt"));

    let letters = vec![Letter { sender: key(ALICE), words: vec![1, 2], fee: 5000 }];
    let cut = Cut { slot: 3, letters, woke: false, reward: 5000, budget: 7, places: 8, asset_spent: vec![], asset_budgets: vec![], asset_places: 0 };
    let w = brain::given(&Agent { memory: vec![5], ..Agent::default() }, &cut, &key(BOB)).unwrap();
    assert_eq!((w.len(), w.iter().fold(0u64, |h, x| h.wrapping_mul(31).wrapping_add(*x))), (224, 10782233073417586279));
}

/// Lean `Kat.callStates`: a brain asks for the same call twice in each of two episodes, the later call is answered first each time, and no receipt is taken again.
#[test]
fn calls_are_answered_in_any_order_and_a_receipt_pays_once() {
    let (t, me, out) = (terms(), key(ME), Kat(draws().0, two_an_episode));
    let ask = [7, REQUEST, 0, 0, 0, 0, 0, 0, 50_000, 0];
    let mut words = [&[2, 11, 12, 0, 0, 0, 0, 0, 0][..], &ask, &ask].concat();
    words.resize(89, 0);
    let crank = Move::Crank { keeper: KEEPER, shown: Some(Shown { words, proof: vec![1] }) };
    let fulfil = |keeper, n| Move::Fulfil { keeper, receipt: Receipt(vec![n]) };
    let moves = [
        (1, Move::Fund { from: key(ALICE), lamports: 3_000_000 }), (2, mail(ALICE, &[1], 5000)), (3, Move::Cut), (5, crank.clone()), (6, fulfil(KEEPER, 1)),
        (6, fulfil(KEEPER, 0)), (7, Move::Cut), (9, crank), (10, fulfil(KEEPER, 3)), (10, fulfil(KEEPER, 2)),
    ];
    let mut all = vec![Agent::new(Mind::Vk(key(BRAIN)))];
    for (slot, m) in &moves {
        let s = all.last().unwrap();
        let (n, gain) = s.step(&t, &me, *slot, &out, m).unwrap();
        assert_eq!(n.held() as i128, s.held() as i128 + gain);
        assert_eq!(Agent::from_bytes(&n.to_bytes()).as_ref(), Some(&n));
        let l = AgentLeg { receiver: None, terms: t.clone(), before: s.clone(), action: m.clone(), number: 1 };
        assert_eq!(AgentLeg::from_bytes(&l.to_bytes()), Some(l));
        all.push(n);
    }
    let firsts: Vec<u64> = all.iter().map(|s| u64::from_le_bytes(s.commitment()[..8].try_into().unwrap())).collect();
    assert_eq!(firsts, [
        14728500411291221409, 3963342862860318955, 17676001034057764111, 7133646485373621135, 7211085783543912033, 766624625659712097, 11987680421520726510,
        17030232049009223438, 574058101572139794, 5071031566408431984, 1807981841818854734,
    ]);
    let last = all.last().unwrap();
    assert_eq!((last.held(), last.dues.len()), (2_810_000, 0));
    assert_eq!(last.inbox.iter().map(|l| l.words.clone()).collect::<Vec<_>>(), [[3, 1, 2, 3, 4, 5, 6, 7], [2, 1, 2, 3, 4, 5, 6, 7]]);

    // The other way round it is the same agent, but for the order of the two letters.
    let two = |s: &Agent, a, b| {
        let (s, x) = s.step(&t, &me, 6, &out, &fulfil(KEEPER, a)).unwrap();
        let (s, y) = s.step(&t, &me, 6, &out, &fulfil(KEEPER, b)).unwrap();
        (s, x + y)
    };
    let ((x, paid), (mut y, paid_too)) = (two(&all[4], 1, 0), two(&all[4], 0, 1));
    assert_ne!(x, y);
    y.inbox.reverse();
    assert_eq!((x, paid), (y, paid_too));

    // A receipt that was paid is for nothing again, not when the agent waits for the same call under other numbers; and it is its keeper's alone.
    for s in &all[6..] {
        for n in [0, 1] {
            assert!(s.step(&t, &me, 10, &out, &fulfil(KEEPER, n)).unwrap_err().contains("no payment waits"));
        }
    }
    assert_eq!(all[8].dues.iter().map(|d| d.way.clone()).collect::<Vec<_>>(), [0, 1].map(|place| Way::Call(Ask { episode: 1, place })));
    assert!(all[8].step(&t, &me, 10, &out, &fulfil(key(BOB), 2)).unwrap_err().contains("another keeper"));
    // An answer that finds no room waits, and is as good after the next cut.
    let full = Agent { inbox: vec![Letter { sender: key(BOB), words: vec![], fee: 5000 }; 8], ..all[4].clone() };
    assert!(full.step(&t, &me, 6, &out, &fulfil(KEEPER, 1)).unwrap_err().contains("does not fit"));
    let after = full.step(&t, &me, 6, &out, &Move::Cut).unwrap().0;
    assert!(after.step(&t, &me, 6, &out, &fulfil(KEEPER, 1)).is_ok());
}

#[test]
fn pay_vec_reserves_all_places_and_collects_each_asset_once() {
    let t = Terms {
        room: 3,
        asset_caps: [7, 8, 9].map(|asset| AssetCap { asset, reserve: 5, epoch_cap: 100 }).to_vec(),
        ..terms()
    };
    let deltas = vec![(9, Amount::Lit(10)), (7, Amount::Lit(20)), (9, Amount::Lit(3)), (8, Amount::Lit(5))];
    let mind = Mind::Reflex(vec![Rule { tag: Some(4), odds: 256, times: 1, does: vec![Does::PayVec { to: Whom::Sender, deltas }] }]);
    let (me, out) = (key(ME), draws());
    let run = |t: &Terms| {
        let mut s = Agent::new(mind.clone());
        for (slot, m) in [
            (1, Move::FundVec { from: key(ALICE), deltas: vec![(7, 100), (8, 100), (9, 100)] }),
            (2, mail(ALICE, &[4], 5000)), (3, Move::Cut), (5, CRANK),
        ] {
            s = s.step(t, &me, slot, &out, &m).unwrap().0;
        }
        s
    };
    let short = run(&Terms { room: 2, ..t.clone() });
    assert!(short.asset_dues.is_empty());
    assert!(short.asset_vaults.iter().all(|v| (v.treasury, v.spent) == (100, 0)));
    let mut s = run(&t);
    assert_eq!(s.asset_dues, [(9, 13), (7, 20), (8, 5)].map(|d| AssetDue { to: key(ALICE), deltas: vec![d], last: 53 }));
    for (place, a, n) in [(1, 7, 20), (1, 8, 5), (0, 9, 13)] {
        let m = Move::CollectAsset { place };
        assert_eq!(m.gains(&s), [(a, -n)]);
        assert_eq!(s.held_of(a), 100);
        let next = s.step(&t, &me, 6, &out, &m).unwrap().0;
        assert_eq!(next.held_of(a), 100 - n as u128);
        assert_eq!(Agent::from_bytes(&next.to_bytes()), Some(next.clone()));
        s = next;
    }
    assert!(s.asset_dues.is_empty());
    assert!(s.step(&t, &me, 7, &out, &Move::CollectAsset { place: 0 }).is_err());
    assert_eq!(asset_totals(&[(7, LIMIT - 1), (8, 1), (7, 1)]), None);
    assert_eq!(asset_dues_of(me, &[(1, 1), (2, 2), (3, 3), (4, 4)], 10).unwrap().len(), 4);
}

#[test]
fn step_collection_binds_the_beneficiary_receiver_and_exact_store_debit() {
    let me = key(ME);
    let terms = Terms { asset_caps: [7, 8].map(|asset| AssetCap { asset, reserve: 0, epoch_cap: 100 }).to_vec(), ..terms() };
    let before = Agent {
        asset_vaults: [7, 8].map(|asset| AssetVault { asset, treasury: 10, spent: 0 }).to_vec(),
        asset_dues: vec![AssetDue { to: key(ALICE), deltas: vec![(8, 13)], last: 53 }],
        ..Agent::new(later())
    };
    let action = Move::CollectAsset { place: 0 };
    let receiver = Some(key(BOB));
    let asks = action.step_asks(&me, &before, 4, receiver).unwrap();
    let store = Store { market: me, asset: 8 };
    assert_eq!(asks.touched, [me, key(ALICE), wide(&store_key(&store)), key(BOB)]);
    let (after, _) = before.step(&terms, &me, 6, &draws(), &action).unwrap();
    let st = LegStatement { tx: wide(&asks.tx()), key: me, nonce: 4, slot: 6, before: before.commitment(), after: after.commitment(), deltas: vec![] };
    let leg = AgentLeg { receiver, terms, before, action, number: 4 };
    let leg = AgentLeg::from_bytes(&leg.to_bytes()).unwrap();
    let rest = leg.check_step(&|d| *d, &draws(), &st).unwrap();
    assert_eq!(rest, [Delta { asset: 8, delta: -13 }]);
    let changed = AgentLeg { receiver: Some(key(55)), ..leg.clone() };
    assert!(changed.check_step(&|d| *d, &draws(), &st).is_err());
    let double = LegStatement { deltas: rest.clone(), ..st.clone() };
    assert!(leg.check_step(&|d| *d, &draws(), &double).is_err());
    let mut missing = asks.clone();
    missing.touched.remove(1);
    assert!(leg.check_step(&|d| *d, &draws(), &LegStatement { tx: wide(&missing.tx()), ..st.clone() }).is_err());
    for debit in [None, Some(-12), Some(-13)] {
        let orders = super::super::fission::Book::default();
        orders.stores_owe(&st, &rest);
        if let Some(delta) = debit {
            let paid = LegStatement {
                key: wide(&store_key(&store)), before: [0; 50], after: [0; 50],
                deltas: vec![Delta { asset: 8, delta }], ..st.clone()
            };
            orders.store(&paid, &store).unwrap();
        }
        assert_eq!(orders.settle().is_ok(), debit == Some(-13));
    }
}

/// Lean `Kat.assetStates`: two letters ask for asset 7 in one epoch. The first is paid 600, and 250 with 100; 600 more would be over the cap, and asset 8 has none.
/// The second would be paid 50 within the cap and 100 over it, so it is paid neither. What nobody collects goes back, and lamports are not touched.
#[test]
fn an_agent_pays_another_asset_within_its_cap_and_reserve() {
    let (t, me, out) = (terms(), key(ME), draws());
    let moves = [
        (1, Move::Fund { from: key(ALICE), lamports: 3_000_000 }),
        (1, Move::FundVec { from: key(ALICE), deltas: vec![(7, 5000)] }),
        (2, mail(ALICE, &[3, 250], 5000)),
        (3, Move::Cut),
        (5, CRANK),
        (6, Move::CollectAsset { place: 0 }),
        (7, mail(ALICE, &[3, 50], 5000)),
        (8, Move::Cut),
        (10, CRANK),
        (70, Move::LapseAsset { place: 0 }),
    ];
    let mut all = vec![Agent::new(mind())];
    for (slot, m) in &moves {
        let s = all.last().unwrap();
        let (n, gain) = s.step(&t, &me, *slot, &out, m).unwrap();
        assert_eq!(n.held() as i128, s.held() as i128 + gain);
        // Of asset 7 the account has what the move gives it more.
        let gained: i128 = m.gains(s).iter().filter(|g| g.0 == 7).map(|g| g.1).sum();
        assert_eq!(n.held_of(7) as i128, s.held_of(7) as i128 + gained);
        assert_eq!(Agent::from_bytes(&n.to_bytes()).as_ref(), Some(&n));
        let l = AgentLeg { receiver: None, terms: t.clone(), before: s.clone(), action: m.clone(), number: 1 };
        assert_eq!(AgentLeg::from_bytes(&l.to_bytes()), Some(l));
        all.push(n);
    }
    let firsts: Vec<u64> = all.iter().map(|s| u64::from_le_bytes(s.commitment()[..8].try_into().unwrap())).collect();
    assert_eq!(firsts, [
        8710041778485480405, 2014366778518855054, 5763291993002807244, 14220466950444252316, 5885123109903274890, 5424298593505912775, 7848398710656295395,
        7797673691888881576, 8358309721353179371, 2770674086614321664, 5799005780292784607,
    ]);
    assert_eq!(all[5].asset_vaults, [AssetVault { asset: 7, treasury: 4050, spent: 950 }]);
    assert_eq!(all[5].asset_dues.iter().map(|d| d.deltas.clone()).collect::<Vec<_>>(), [vec![(7, 600)], vec![(7, 250), (7, 100)]]);
    let last = all.last().unwrap();
    assert_eq!(last.asset_vaults, [AssetVault { asset: 7, treasury: 4400, spent: 950 }]);
    assert_eq!((last.asset_dues.len(), &last.memory[..], last.treasury, last.spent), (0, &[0, 0, 0, 0, 2][..], 3_000_000, 0));

    // Lamports are no other asset, an asset is given with something, and one that the terms do not name is not taken.
    for deltas in [vec![(NATIVE, 5)], vec![(7, 0)], vec![(8, 5)], vec![]] {
        assert!(Agent::new(mind()).step(&t, &me, 1, &out, &Move::FundVec { from: key(ALICE), deltas }).is_err());
    }
    // A payment can be collected up to its last slot, and goes back after it.
    assert!(all[6].step(&t, &me, 53, &out, &Move::LapseAsset { place: 0 }).unwrap_err().contains("up to slot 53"));

    // The leg of a move moves of each asset what the move does.
    let (before, action) = (&all[1], &moves[1].1);
    let (after, tx) = (&all[2], wide(&action.asks(&me, before, 4).unwrap().tx()));
    let st = |deltas| LegStatement { tx, key: me, nonce: 4, slot: 1, before: before.commitment(), after: after.commitment(), deltas };
    let l = AgentLeg { receiver: None, terms: t.clone(), before: before.clone(), action: action.clone(), number: 4 };
    l.check(&|d| *d, &out, &st(vec![Delta { asset: 7, delta: 5000 }])).unwrap();
    for deltas in [vec![], vec![Delta { asset: 7, delta: 4999 }], vec![Delta { asset: 7, delta: 5000 }, Delta { asset: NATIVE, delta: 1 }]] {
        assert!(l.check(&|d| *d, &out, &st(deltas)).unwrap_err().contains("does not move"));
    }
    let (before, action) = (&all[5], &moves[5].1);
    let (after, tx) = (&all[6], wide(&action.asks(&me, before, 4).unwrap().tx()));
    let st = LegStatement { tx, key: me, nonce: 4, slot: 6, before: before.commitment(), after: after.commitment(), deltas: vec![Delta { asset: 7, delta: -600 }] };
    AgentLeg { receiver: None, terms: t.clone(), before: before.clone(), action: action.clone(), number: 4 }.check(&|d| *d, &out, &st).unwrap();
}

/// Lean `Kat.gives3`: a letter of three words, a promise, and a payment of asset 7 in two parts, in seven places.
fn gives3() -> Vec<u64> {
    let place = |n: u64, k: &Key, a: u64, b: u64| -> Vec<u64> { std::iter::once(n).chain(brain::key_words(k)).chain([a, b]).collect() };
    let more = |ws: &[u64]| -> Vec<u64> {
        let mut p = vec![8];
        p.extend(ws);
        p.resize(10, 0);
        p
    };
    let h = brain_promise();
    let words = |b: &[u8; 32]| -> Vec<u64> { b.chunks(8).map(|c| u64::from_le_bytes(c.try_into().unwrap())).collect() };
    let (root, stapled, lattice) = (words(&h.full_membrane_root), words(&h.stapled_value_digest), words(&h.lattice_bound_digest));
    let mut w = vec![0; 9];
    w.extend(place(3, &key(BOB), 6000, 3));
    w.extend(more(&[41, 42, 43]));
    w.extend(place(6, &gate_vk(), 77, 0));
    w.extend(more(&[h.open_era, h.expiry_era, root[0], root[1], root[2], root[3], stapled[0], stapled[1], stapled[2]]));
    w.extend(more(&[stapled[3], lattice[0], lattice[1], lattice[2], lattice[3]]));
    w.extend(place(9, &key(ALICE), 2, 0));
    w.extend(more(&[7, 300, 7, 200]));
    w.resize(89, 0);
    w
}

/// Lean `Kat.brainPromise`.
fn brain_promise() -> SoonPortHeader {
    SoonPortHeader { soon_id: 77, mode: PipelineMode::Arg, ..promise() }
}

/// Lean `Kat.brain3States`: a brain's acts that take more than one place are read as Lean reads them, and done.
#[test]
fn a_brains_acts_take_more_than_one_place() {
    let (t, me, out) = (terms(), key(ME), draws());
    let acts = vec![
        Act::Write { to: key(BOB), words: vec![41, 42, 43], fee: 6000 },
        Act::Soon(brain_promise()),
        Act::PayVec { to: key(ALICE), deltas: vec![(7, 300), (7, 200)] },
    ];
    assert_eq!(gives3().len(), 89);
    assert_eq!(brain::read(&gives3()).1, acts);
    assert_eq!(brain::places(&gives3()), [0, 2, 5]);
    // A place that goes on from nothing is no act, and a promise without both of its further places is none.
    let mut later_places = gives3()[10..].to_vec();
    later_places.resize(89, 0);
    assert_eq!(brain::read(&later_places).1, acts[1..]);
    let mut first_places = gives3()[..49].to_vec();
    first_places.resize(89, 0);
    assert_eq!(brain::read(&first_places).1, acts[..1]);

    let shown = Shown { words: gives3(), proof: vec![1] };
    let moves = [
        (1, Move::Fund { from: key(ALICE), lamports: 3_000_000 }),
        (1, Move::FundVec { from: key(ALICE), deltas: vec![(7, 5000)] }),
        (2, mail(ALICE, &[1], 5000)),
        (3, Move::Cut),
        (5, Move::Crank { keeper: KEEPER, shown: Some(shown.clone()) }),
    ];
    let mut all = vec![Agent::new(Mind::Vk(key(BRAIN)))];
    for (slot, m) in &moves {
        let s = all.last().unwrap();
        let (n, gain) = s.step(&t, &me, *slot, &out, m).unwrap();
        assert_eq!(n.held() as i128, s.held() as i128 + gain);
        assert_eq!(Agent::from_bytes(&n.to_bytes()).as_ref(), Some(&n));
        let l = AgentLeg { receiver: None, terms: t.clone(), before: s.clone(), action: m.clone(), number: 1 };
        assert_eq!(AgentLeg::from_bytes(&l.to_bytes()), Some(l));
        all.push(n);
    }
    let (_, o) = all[4].episode(&t, &me, 5, &out, Some(&shown)).unwrap();
    assert_eq!((o.acts, o.refused), (acts, vec![]));
    let firsts: Vec<u64> = all.iter().map(|s| u64::from_le_bytes(s.commitment()[..8].try_into().unwrap())).collect();
    assert_eq!(firsts, [14728500411291221409, 3963342862860318955, 15191162383234649067, 11438123305852807159, 14261909600366135310, 6944566939852053091]);
    let last = all.last().unwrap();
    assert_eq!(last.dues, [Due { to: key(BOB), lamports: 6000, way: Way::Letter(vec![41, 42, 43]), last: 53 }]);
    assert_eq!(last.asset_dues, [AssetDue { to: key(ALICE), deltas: vec![(7, 300), (7, 200)], last: 53 }]);
    assert_eq!((&last.asset_vaults[..], last.treasury, last.spent), (&[AssetVault { asset: 7, treasury: 4500, spent: 500 }][..], 2_994_000, 6000));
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

/// A brain that nobody can run is another brain: with the network's circuit and no run order it has a key of its own, so it does not take the network's place.
#[test]
fn a_brains_key_is_of_its_run_order_too() {
    let (slbc, slrn) = Brain::letters().parts();
    let same = Brain::load(slbc.to_vec(), slrn.to_vec()).unwrap();
    assert_eq!(same.digest(), Brain::letters().digest());
    let idle = Brain::load(slbc.to_vec(), vec![]).unwrap();
    assert_ne!(idle.digest(), Brain::letters().digest());
}

/// A rule's count is in the word of the memory at its place, so an agent that keeps fewer words than it has rules would forget it.
#[test]
fn a_reflex_has_a_word_for_the_count_of_each_rule() {
    let rule = Rule { tag: Some(1), odds: 256, times: 1, does: vec![] };
    let mind = Mind::Reflex(vec![rule; 3]);
    assert!(Terms { words: 3, ..terms() }.suits(&mind) && !Terms { words: 2, ..terms() }.suits(&mind));
}

/// The context that Lean `Kat` has for a call.
#[test]
fn a_context_is_leans() {
    let c = call::context(&key(ME), &Ask { episode: 3, place: 1 }, &key(REQUEST), &KEEPER);
    assert_eq!(u64::from_le_bytes(c[..8].try_into().unwrap()), 16222958179319428218);
}

/// A receipt answers the offer that its session was made for: of that agent, under that number, for that keeper.
#[test]
fn a_notarized_call_answers_the_offer_it_was_made_for() {
    use crate::zktls_oracle::tests::pqtlsn::price_call;
    let (t, me, host) = (terms(), key(ME), Host::default());
    let ask = |episode, place| Ask { episode, place };
    let made = |a: Ask, k: &Key| price_call(|request| call::context(&me, &a, request, k));
    let (call, receipt) = made(ask(4, 0), &KEEPER);
    assert_eq!(call::Call::from_bytes(&call.to_bytes()).as_ref(), Some(&call));
    let shown = call.with(&ask(4, 0), &KEEPER, &receipt);
    let a = call::answered(&me, &shown).unwrap();
    assert_eq!((a.request, a.ask, a.keeper, &a.words), (call.digest(), ask(4, 0), KEEPER, &call::answer_words(&call.read(&receipt).unwrap().0)));
    assert_eq!(a.words[0], 6, "187.42");
    // The same session under another number, for another keeper, or shown to another agent.
    let other = [(me, ask(4, 1), KEEPER), (me, ask(5, 0), KEEPER), (me, ask(4, 0), key(BOB)), (key(BOB), ask(4, 0), KEEPER)];
    for (me, a, k) in other {
        assert!(call::answered(&me, &call.with(&a, &k, &receipt)).unwrap_err().contains("another offer"));
    }
    // A session that was made for nobody, and one whose context was changed after the seats signed.
    let (plain, untouched) = price_call(|_| [0; 32]);
    assert!(call::answered(&me, &plain.with(&ask(4, 0), &KEEPER, &untouched)).unwrap_err().contains("another offer"));
    let at = receipt.windows(32).position(|w| w == call::context(&me, &ask(4, 0), &call.digest(), &KEEPER)).unwrap();
    let mut bent = receipt.clone();
    bent[at..at + 32].copy_from_slice(&call::context(&me, &ask(4, 1), &call.digest(), &KEEPER));
    assert!(call::answered(&me, &call.with(&ask(4, 1), &KEEPER, &bent)).unwrap_err().contains("not a receipt"));

    // An agent that asked twice for the same call is told twice, in either order, and pays each session once.
    let due = |place| Due { to: call.digest(), lamports: 50_000, way: Way::Call(ask(4, place)), last: 90 };
    let s = Agent { episode: 5, dues: vec![due(0), due(1)], ..Agent::default() };
    let (same, second) = made(ask(4, 1), &KEEPER);
    assert_eq!(same, call);
    let fulfil = |shown: &[u8]| Move::Fulfil { keeper: KEEPER, receipt: Receipt(shown.to_vec()) };
    let shown_too = call.with(&ask(4, 1), &KEEPER, &second);
    let (s, gain) = s.step(&t, &me, 7, &host, &fulfil(&shown_too)).unwrap();
    assert_eq!((gain, &s.dues[..]), (-45_000, &[due(0)][..]));
    assert!(s.step(&t, &me, 7, &host, &fulfil(&shown_too)).unwrap_err().contains("no payment waits"));
    let (s, gain) = s.step(&t, &me, 7, &host, &fulfil(&shown)).unwrap();
    assert_eq!((gain, s.dues.len()), (-45_000, 0));
    let mut words = a.words;
    words.truncate(8);
    assert_eq!(s.inbox, vec![Letter { sender: call.digest(), words, fee: 5000 }; 2]);
}

/// Lean `Quote.region`: it pays the sender of `[5, a, b, p]` `a * p + b * p`.
fn quotes() -> Arc<Brain> {
    let (c, r) = (include_bytes!("../../artifacts/agent_mind/quote.slbc"), include_bytes!("../../artifacts/agent_mind/quote.slrn"));
    Arc::new(Brain::load(c.to_vec(), r.to_vec()).unwrap())
}

/// Lean `self_paid_ratchet`: an agent with nobody's key pays whoever finds its brain with fewer products, out of what its terms let it spend, and thinks with that one from then on.
#[test]
fn an_agent_pays_a_stranger_for_a_cheaper_brain_and_thinks_with_it() {
    use super::super::bounty_hunter::supercompile_slbc_slrn;

    let (me, old, finder) = (key(ME), quotes(), [9u8; 32]);
    let asks = BrainAsks { reward: 1_000, weights: Weights::default() };
    let t = Terms { words: 16, asks: Some(asks), ..terms() };
    assert!(t.fits() && Terms::from_bytes(&t.to_bytes()) == Some(t.clone()));
    assert!(!Terms { asks: Some(BrainAsks { reward: 1, weights: Weights { mul: 0, and: 0, shifted: 0, shout: 0 } }), ..t.clone() }.fits(), "weights by which nothing is lighter");
    let mut host = Host { draws: draws().0, brains: [(old.digest(), old.clone())].into() };
    let does = |s: &Agent, slot, host: &Host, m: &Move| s.step(&t, &me, slot, host, m);
    let quote = mail(ALICE, &[5, 300, 500, 40], 5000);
    let episode = |s: &Agent, at: u64, host: &Host| {
        let s = does(s, at, host, &quote).unwrap().0;
        let s = does(&s, at, host, &Move::Cut).unwrap().0;
        let shown = s.prove(&t, &me, at + 2, host).unwrap();
        (does(&s, at + 2, host, &Move::Crank { keeper: KEEPER, shown: shown.clone() }).unwrap().0, shown.unwrap(), s)
    };

    // It answers a quote with 16 products, two for each letter that it could have read.
    let s = Agent { treasury: 1_100_000, ..Agent::new(Mind::Vk(old.digest())) };
    let (s, thought, _) = episode(&s, 3, &host);
    assert_eq!((s.dues[0].to, s.dues[0].lamports, s.treasury), (key(ALICE), 32_000, 1_068_000));

    // A stranger looks for a better one. The certificate is of the two brains and of who found it.
    let up = supercompile_slbc_slrn(old.parts().0, old.parts().1, &asks.weights).unwrap().expect("one product for two");
    assert_eq!((up.before.mul_rows, up.after.mul_rows), (16, 8));
    let certificate = up.certificate(old.parts().0, old.parts().1, &finder);
    let better = Parts::of(&up.slbc, &up.slrn);
    let saved = up.before.weigh(&asks.weights) - up.after.weigh(&asks.weights);
    let improve = |finder, prize| Move::Improve { brain: better.clone(), certificate: Receipt(certificate.clone()), finder, prize };
    // What is over the reserve is all that there is to pay with, and it is less than what the improvement is worth.
    let prize = s.prize(&t, 7, &host, &better, &certificate, &finder).unwrap();
    assert_eq!((prize, saved > 68), (68_000, true));
    let (after, gain) = does(&s, 7, &host, &improve(finder, prize)).unwrap();
    let new = better.load().unwrap();
    assert_eq!((gain, after.treasury, after.spent), (-68_000, t.reserve, s.spent + 68_000));
    assert_eq!(after.mind, Mind::Vk(new.digest()));
    assert_eq!(after.held(), (i128::try_from(s.held()).unwrap() + gain) as u128);

    // Nobody else has it by the same certificate, nobody has more or less than it earns, and an account that has it does not pay for it again.
    assert!(does(&s, 7, &host, &improve([8; 32], prize)).unwrap_err().contains("another finder"));
    for n in [prize - 1, prize + 1, 0] {
        assert!(does(&s, 7, &host, &improve(finder, n)).unwrap_err().contains("earns 68000"));
    }
    host.brains.insert(new.digest(), Arc::new(new));
    assert!(does(&after, 8, &host, &improve(finder, 0)).unwrap_err().contains("other circuits"));
    // A rich one pays for each unit saved, within the epoch's cap, whose count begins anew with the epoch.
    let rich = Agent { treasury: 9_000_000, ..s.clone() };
    let earns = |s: &Agent, slot, reward| s.prize(&Terms { asks: Some(BrainAsks { reward, ..asks }), ..t.clone() }, slot, &host, &better, &certificate, &finder).unwrap();
    assert_eq!(u128::from(earns(&rich, 7, 1_000)), saved * 1_000);
    assert_eq!((earns(&rich, 7, 1 << 40), earns(&rich, 107, 1 << 40)), (t.epoch_cap - s.spent, t.epoch_cap));
    // An agent that pays for none, or whose mind is no brain, takes none. Nor is a brain changed under an episode.
    assert!(s.step(&Terms { asks: None, ..t.clone() }, &me, 7, &host, &improve(finder, prize)).is_err());
    assert!(does(&Agent { mind: later(), ..s.clone() }, 7, &host, &improve(finder, prize)).unwrap_err().contains("no brain"));
    let busy = does(&does(&s, 7, &host, &quote).unwrap().0, 7, &host, &Move::Cut).unwrap().0;
    assert!(does(&busy, 8, &host, &improve(finder, prize)).unwrap_err().contains("under way"));

    // The leg pays an address on L1, and it is the finder's.
    let number = 4;
    let leg = |finder| -> (AgentLeg, LegStatement) {
        let action = improve(finder, prize);
        let st = LegStatement {
            tx: wide(&action.asks(&me, &s, number).unwrap().tx()), key: me, nonce: 4, slot: 7, before: s.commitment(), after: after.commitment(),
            deltas: vec![Delta { asset: NATIVE, delta: -(prize as i64) }],
        };
        (AgentLeg { terms: t.clone(), before: s.clone(), action, number, receiver: None }, st)
    };
    let (l, st) = leg(finder);
    assert_eq!(l.action.asks(&me, &s, number).unwrap().exits, [Crossing::value(key_of(&finder), prize)]);
    let l = AgentLeg::from_bytes(&l.to_bytes()).unwrap();
    l.check(&|d| *d, &host, &st).unwrap();
    assert!(l.check(&|d| *d, &host, &LegStatement { tx: leg([8; 32]).1.tx, ..st.clone() }).unwrap_err().contains("another transaction"));
    assert!(leg([8; 32]).0.check(&|d| *d, &host, &st).is_err());

    // With the better brain it answers the next letter as the first would have, and a proof under the first is none under this one.
    let fed = does(&after, 10, &host, &Move::Fund { from: key(ALICE), lamports: 900_000 }).unwrap().0;
    let (next, again, cut) = episode(&fed, 20, &host);
    assert_eq!((next.dues[1].to, next.dues[1].lamports), (key(ALICE), 32_000));
    assert_eq!(again.words[2..], thought.words[2..]);
    let under_old = Agent { mind: Mind::Vk(old.digest()), ..cut.clone() }.prove(&t, &me, 22, &host).unwrap();
    assert!(does(&cut, 22, &host, &Move::Crank { keeper: KEEPER, shown: under_old }).is_err());
}
