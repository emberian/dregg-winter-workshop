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
    Mind(vec![Rule { tag: Some(1), odds: 256, times: 1000, does: vec![Does::Pay { to: Whom::Sender, lamports: Amount::Lit(7) }] }])
}

/// Lean `Kat.mind`.
fn mind() -> Mind {
    let (bob, alice) = (Whom::Lit(key(BOB)), Whom::Lit(key(ALICE)));
    let rule = |tag, odds, times, does| Rule { tag, odds, times, does };
    Mind(vec![
        rule(Some(1), 128, 9, vec![Does::Pay { to: Whom::Sender, lamports: Amount::Word(1) }, Does::Wake { after: 3 }]),
        rule(Some(1), 256, 9, vec![Does::Write { to: bob, words: vec![4, 5], fee: Amount::Lit(6000) }]),
        rule(Some(2), 256, 1, vec![Does::Send { to: bob, lamports: Amount::Lit(400_000) }, Does::Tool { intent: 3 }]),
        rule(None, 256, 1, vec![Does::Become { mind: later().digest() }, Does::Pay { to: alice, lamports: Amount::Lit(300_000) }]),
    ])
}

fn draws() -> Draws {
    (0..200).map(|t| (t, key(t))).collect()
}

fn mail(from: u64, words: &[u64], fee: u64) -> Move {
    Move::Mail(Letter { sender: key(from), words: words.to_vec(), fee })
}

const CRANK: Move = Move::Crank { keeper: [7; 50] };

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
        1644368244725671237, 2586268062530553129, 15918597236556998166, 153230151612480004, 14440752325673551179, 14158014909632995051, 12510736284436815650,
        13069548504556240417, 14027208736930431255, 12846689281105824055, 1430650778886799753, 14884635202031924641, 15342651487583231930,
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
    assert!(s.step(&t, &me, 9, &Draws::new(), &CRANK).unwrap_err().contains("does not know the draw"));
    // The draw matters.
    let outcomes: Vec<_> = (0..32).map(|d| s.outcome(&t, &me, s.cut.as_ref().unwrap(), &key(d)).memory).collect();
    assert!(outcomes.iter().any(|o| *o != outcomes[0]));
}

/// A mind that asks for everything, over and over, gets what the terms let it have.
#[test]
fn a_mind_cannot_spend_the_reserve_or_more_than_the_cap() {
    let (t, me) = (terms(), key(ME));
    let greedy = Mind(vec![Rule {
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
    let thief = AgentLeg { action: Move::Crank { keeper: [8; 50] }, ..c.clone() };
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
