// SPDX-License-Identifier: AGPL-3.0-or-later
use super::super::{Beacon, BeaconTree, Host, Opening, Whom};
use super::*;
use crate::solana_squared::step::tx_of;

/// The digest of the exit that pays `n` lamports to `to` above (Lean `exitD`).
fn exit(to: &Root, n: u64) -> Root {
    let zero = [0; 4];
    h(*to, h(zero, h([8, n, 0, 0], zero)))
}

const ME: Root = [0xa9e47, 1, 2, 3];
const ALICE: Root = [0xa11ce, 4, 5, 6];
const BOB: Root = [0xb0b, 7, 8, 9];
const INSTANCE: Root = [12, 13, 14, 15];

fn trees() -> Vec<BeaconTree> {
    (0..3).map(|j| BeaconTree::new([j + 1; 4], 6, j)).collect()
}

fn opening(slot: u64) -> Opening {
    Opening(trees().iter().map(|t| t.open(slot).unwrap()).collect())
}

fn terms() -> Terms {
    let beacon = Beacon { depth: 6, roots: trees().iter().map(BeaconTree::root).collect() };
    Terms { least: 5000, reserve: 1_000_000, epoch_cap: 500_000, epoch_slots: 100, bounty: 10_000, room: 8, words: 8, lapse: 16, delay: 20, asset_caps: vec![], soon_vks: vec![], asks: None, beacon }
}

/// Pays what a letter of the first kind asks for, half of the time; writes to Bob for each of the second, and wakes later; and then pays Alice, above and here.
fn mind() -> Mind {
    let rule = |tag, odds, times, does| Rule { tag, odds, times, does };
    Mind::Reflex(vec![
        rule(Some(1), 128, 9, vec![Does::Pay { to: Whom::Sender, lamports: Amount::Word(1) }, Does::Wake { after: 3 }]),
        rule(Some(2), 256, 9, vec![Does::Write { to: Whom::Lit(wide(&BOB)), words: vec![4, 5], fee: Amount::Lit(6000) }, Does::Wake { after: 4 }]),
        rule(None, 256, 1, vec![Does::Send { to: Whom::Lit(wide(&ALICE)), lamports: Amount::Lit(100_000) }, Does::Pay { to: Whom::Lit(wide(&ALICE)), lamports: Amount::Lit(40_000) }]),
    ])
}

fn mail(from: Root, words: &[u64], fee: u64) -> Move {
    Move::Mail(Letter { sender: wide(&from), words: words.to_vec(), fee })
}

fn crank(slot: u64) -> Move {
    Move::Crank { keeper: wide(&ALICE), opening: opening(slot), shown: None }
}

/// A leg, and its place in a transaction that the move may be in.
fn leg(before: &Agent, action: Move, slot: u64) -> (AgentLeg, Place) {
    let l = AgentLeg { terms: terms(), before: before.clone(), action, number: 6, receiver: None };
    let tx = l.action.asks(&wide(&ME), before, 6).unwrap().tx();
    (l, Place { tx, nonce: 11, slot, key: ME, inst: INSTANCE })
}

fn moves() -> Vec<(u64, Move)> {
    vec![
        (1, Move::Fund { from: wide(&ALICE), lamports: 3_000_000 }),
        (2, mail(ALICE, &[1, 70_000], 5000)),
        (2, mail(BOB, &[1, 60_000], 9000)),
        (3, mail(BOB, &[2], 5000)),
        (3, mail(BOB, &[], 5000)),
        (3, Move::Cut),
        (4, Move::Fund { from: wide(&BOB), lamports: 1 }),
        (5, crank(4)),
        (9, Move::Cut),
        (10, mail(BOB, &[7], 5000)),
        (11, crank(10)),
        (12, Move::Cut),
        (29, Move::Pass),
    ]
}

/// The places in [`moves`] of the first episode and of the one that a wakeup is in.
const EPISODE: usize = 7;
const WOKEN: usize = 10;

fn agents() -> Vec<(u64, Agent, Move)> {
    let mut s = Agent::new(mind());
    moves().into_iter().map(|(slot, m)| {
        let before = s.clone();
        s = s.step(&terms(), &wide(&ME), slot, &Host::default(), &m).unwrap_or_else(|e| panic!("{slot} {m:?}: {e}")).0;
        (slot, before, m)
    }).collect()
}

/// Every kind of move: the emitted program makes it as [`Agent::step`] does, and names its place.
#[test]
fn the_program_makes_an_agents_moves() {
    let all = agents();
    assert!(all.iter().any(|(_, s, m)| matches!(m, Move::Cut) && s.inbox.is_empty()), "a wakeup that the agent pays for");
    for (slot, before, m) in &all {
        let (l, p) = leg(before, m.clone(), *slot);
        let e = l.run(&p).unwrap_or_else(|e| panic!("slot {slot}, {m:?}: {e}"));
        println!("{slot} {}: {:?}", region(m).unwrap(), SemTileCounts::of(&e));
        assert!(SemTileCounts::of(&e).fits(room()));
    }
    // Its payments by the ways that they leave by, and back.
    let (slot, s, m) = &all[WOKEN];
    let after = s.step(&terms(), &wide(&ME), *slot, &Host::default(), m).unwrap().0;
    assert!([Way::Here, Way::Above].iter().all(|w| after.dues.iter().any(|d| d.way == *w)) && after.dues.iter().any(|d| matches!(d.way, Way::Letter(_))));
    for (place, d) in after.dues.iter().enumerate() {
        let place = place as u64;
        for (action, slot) in [(Move::Collect { place }, 12), (Move::Lapse { place }, d.last + 1)] {
            let (l, p) = leg(&after, action.clone(), slot);
            l.run(&p).unwrap_or_else(|e| panic!("{action:?}: {e}"));
        }
        let (l, p) = leg(&after, Move::Lapse { place }, d.last);
        assert!(l.run(&p).is_err(), "it can still be collected");
    }
    println!("room {:?}", room());
}

/// What a run makes of an arena that somebody made by hand, for the statement that they want.
fn forged(l: &AgentLeg, p: &Place, after: &Agent, gain: i128, arena: Vec<u64>) -> bool {
    l.execute(p, after, gain, arena).is_ok()
}

/// The program refuses what no agent does, whatever is in the heap. Nothing here goes through the checks of [`Agent::step`].
#[test]
fn the_program_refuses_what_no_agent_does() {
    let all = agents();
    let (slot, s, m) = &all[EPISODE];
    let (l, p) = leg(s, m.clone(), *slot);
    let c = s.cut.clone().unwrap();
    let me = wide(&ME);
    let (after, gain) = s.step(&l.terms, &me, *slot, &Host::default(), m).unwrap();
    let good = l.arena(&p, &after, gain).unwrap();
    assert!(forged(&l, &p, &after, gain, good.clone()));
    // One word changed among those that say something: nothing is taken for this statement.
    for word in (0..2 * X).chain(2 * X..2 * X + 12).chain(2 * DRAW..2 * DRAW + 4) {
        let read = !matches!(word, 28..=43 | 124..=127) && good[word] != good[word] ^ 1;
        let mut bad = good.clone();
        bad[word] ^= 1;
        // The cells of the leg's own place are what it states, so there another statement comes out.
        assert!(!read || !forged(&l, &p, &after, gain, bad), "word {word}");
    }
    // Another slot's secrets, and a secret that is no tree's. The heap is made as for the right one, with its draw.
    let by = |o: Opening| Move::Crank { keeper: wide(&ALICE), opening: o, shown: None };
    let mut fake = opening(4);
    fake.0[1].secret[2] ^= 1;
    for (what, o) in [("the slot after that", opening(5)), ("the cut's own slot", opening(3)), ("no secret of the tree", fake)] {
        assert!(s.step(&l.terms, &me, *slot, &Host::default(), &by(o.clone())).is_err(), "{what}");
        let draw = chain_of(&o);
        // The agent as it would be if this draw were taken.
        let host = Any(draw);
        let (after, gain) = s.step(&l.terms, &me, *slot, &host, &by(o.clone())).unwrap();
        let arena = arena_with(&l, &p, &after, gain, &o, draw);
        assert!(!forged(&l, &p, &after, gain, arena), "{what}");
    }
    // Before the draw is over, and when the time is.
    for slot in [4, c.slot + l.terms.lapse + 1] {
        let late = Place { slot, ..p };
        assert!(l.run(&late).is_err());
        assert!(!forged(&l, &late, &after, gain, l.arena(&late, &after, gain).unwrap()), "slot {slot}");
    }
    // A second crank of the cut, from the agent that the first left.
    let twice = AgentLeg { before: after.clone(), ..l.clone() };
    assert!(twice.run(&p).is_err());
    let mut again = good.clone();
    again[2 * OLD..2 * OLD + 40].copy_from_slice(after.blocks().as_flattened());
    assert!(!forged(&twice, &p, &after, gain, again));
    // The leg of another account: reusing ME's arena under another key is refused, and another key whose seed drives a different episode is refused even with its own arena.
    assert!(!forged(&l, &Place { key: BOB, ..p }, &after, gain, good.clone()));
    let other_key = [BOB, [1, 2, 3, 4], [5, 6, 7, 8], [9, 10, 11, 12], [13, 14, 15, 16]]
        .into_iter()
        .find(|k| s.step(&l.terms, &wide(k), *slot, &Host::default(), m).unwrap().0 != after)
        .expect("another account key with a distinct episode outcome");
    let other = Place { key: other_key, ..p };
    assert!(!forged(&l, &other, &after, gain, l.arena(&other, &after, gain).unwrap()));
    // A reward for the agent's own money.
    let mut greedy = after.clone();
    greedy.treasury -= 1;
    assert!(!forged(&l, &p, &greedy, gain - 1, l.arena(&p, &greedy, gain - 1).unwrap()));
    // A pass while the episode can still be made.
    let (pass, p2) = leg(s, Move::Pass, c.slot + l.terms.lapse);
    let mut passed = s.clone();
    (passed.treasury, passed.episode, passed.cut) = (s.treasury + c.reward, s.episode + 1, None);
    let at = |slot| Place { slot, ..p2 };
    assert!(!forged(&pass, &p2, &passed, 0, pass.arena(&p2, &passed, 0).unwrap()));
    assert!(forged(&pass, &at(p2.slot + 1), &passed, 0, pass.arena(&at(p2.slot + 1), &passed, 0).unwrap()));
}

/// A payment leaves in a transaction that pays whom it is to, and a letter comes in one that its sender is in.
#[test]
fn a_payment_and_a_letter_are_of_their_transactions() {
    let all = agents();
    let (slot, s, m) = &all[WOKEN];
    let s = s.step(&terms(), &wide(&ME), *slot, &Host::default(), m).unwrap().0;
    let refused = |l: &AgentLeg, p: Place, salt: Root| {
        let (after, gain) = l.before.step(&l.terms, &wide(&ME), p.slot, &Host::default(), &l.action).unwrap();
        let mut arena = l.arena(&p, &after, gain).unwrap();
        arena[2 * DRAW..2 * DRAW + 4].copy_from_slice(&salt);
        !forged(l, &p, &after, gain, arena)
    };
    for (i, d) in s.dues.iter().enumerate() {
        let (l, p) = leg(&s, Move::Collect { place: i as u64 }, 12);
        let to = short(&d.to);
        assert_eq!(exit(&to, d.lamports), dsig_solana_wire::ledger_run::owed(&[dsig_solana_wire::ledger_run::Crossing::value(to, d.lamports)]));
        let salt = [5, 6, 7, 8];
        let here = |k: Root| tx_of(&salt, &[], [ME, k].into_iter());
        let above = |k: Root, n: u64| tx_of(&salt, &[dsig_solana_wire::ledger_run::Crossing::value(k, n)], [ME].into_iter());
        for tx in [here([66; 4]), here(ME), above([66; 4], d.lamports), above(to, d.lamports + 1), tx_of(&salt, &[], [ME].into_iter()), tx_of(&salt, &[], [ME, to, [66; 4]].into_iter())] {
            assert!(refused(&l, Place { tx, ..p }, salt), "{d:?}");
        }
        // Any salt will do for one that is no letter: whoever is paid signs the transaction, or it has the exit.
        match d.way {
            Way::Here => assert!(!refused(&l, Place { tx: here(to), ..p }, salt)),
            Way::Above => assert!(!refused(&l, Place { tx: above(to, d.lamports), ..p }, salt)),
            _ => assert!(refused(&l, Place { tx: here(to), ..p }, salt)),
        }
    }
    let (l, p) = leg(&s, mail(ALICE, &[1, 5], 6000), 12);
    l.run(&p).unwrap();
    let (_, words) = leg(&s, mail(ALICE, &[1, 9], 6000), 12);
    let (_, sender) = leg(&s, mail(BOB, &[1, 5], 6000), 12);
    for tx in [words.tx, sender.tx, here_of(ALICE)] {
        assert!(l.run(&Place { tx, ..p }).is_err());
    }
}

fn here_of(k: Root) -> Root {
    tx_of(&[5; 4], &[], [k, ME].into_iter())
}

/// A receiver that takes any draw: what a keeper would want.
struct Any(Root);

impl super::super::Outside for Any {
    fn draw(&self, _: &Terms, _: u64, _: &Opening) -> Result<Root, String> {
        Ok(self.0)
    }

    fn verify(&self, _: &super::super::Digest, _: &[u64], _: &super::super::Shown) -> Result<(), String> {
        Err("no brain here".into())
    }

    fn brain(&self, _: &super::super::Digest) -> Option<&super::super::Brain> {
        None
    }

    fn answered(&self, _: &super::super::Key, _: &[u8]) -> Result<super::super::Answer, String> {
        Err("no receipt here".into())
    }
}

fn chain_of(o: &Opening) -> Root {
    crate::solana_squared::step::chain(&o.0.iter().map(|s| s.secret).collect::<Vec<_>>())
}

/// The heap of a crank with these secrets, whatever the terms' trees say of them.
fn arena_with(l: &AgentLeg, p: &Place, after: &Agent, gain: i128, o: &Opening, draw: Root) -> Vec<u64> {
    let mut heap = l.arena_of(p, after, gain).unwrap();
    l.episode_heap_with(&mut heap, &wide(&p.key), o, draw).unwrap();
    heap.0.resize(heap.0.len().next_multiple_of(4), 0);
    heap.0
}

/// A proof of an episode says so to whoever has the program's shape, and one of another leg does not.
#[test]
fn an_episode_is_proved_as_the_leg_of_its_account() {
    let dir = std::path::Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm/artifacts/sem_vm/verifier"));
    let shape = crate::solana_squared::step::closing::descriptor(&dir, SHAPE).expect("the agent's descriptor (scripts/emit-all panzk/verifier-agent)");
    let all = agents();
    let (slot, s, m) = &all[EPISODE];
    let (l, p) = leg(s, m.clone(), *slot);
    let (after, gain) = s.step(&l.terms, &wide(&ME), *slot, &Host::default(), m).unwrap();
    let claim = Claim::Leg {
        tx: p.tx, key: ME, commitment: after.root(), moves: crate::solana_squared::step::Moves::lamports(gain as i64), before: s.root(), vk: key(&l.terms, shape.digest()).bound_vk(), nonce: p.nonce, slot: p.slot,
    };
    let begun = std::time::Instant::now();
    let proved = l.prove(&INSTANCE, &claim, shape.clone(), [4; 32]).unwrap();
    println!("an episode: {:.1?}, {} words of a closing's heap", begun.elapsed(), shape.block_words());
    proved.proof.verify().unwrap();
    // As another node reads it, and its verifier runs it.
    let sent = crate::solana_squared::step::closing::ProgramCall::from_node_bytes(&proved.node_bytes().unwrap()).unwrap();
    sent.check_node(&INSTANCE, &claim).unwrap();
    assert!(sent.check_node(&[9; 4], &claim).is_err(), "another ledger");
    let with = |f: &dyn Fn(&mut Claim)| {
        let mut c = claim.clone();
        f(&mut c);
        c
    };
    let wrong: [(&str, Claim); 6] = [
        ("another transaction", with(&|c| if let Claim::Leg { tx, .. } = c { tx[0] ^= 1 })),
        ("another account", with(&|c| if let Claim::Leg { key, .. } = c { *key = BOB })),
        ("another slot", with(&|c| if let Claim::Leg { slot, .. } = c { *slot += 1 })),
        ("another count", with(&|c| if let Claim::Leg { nonce, .. } = c { *nonce += 1 })),
        ("more lamports", with(&|c| if let Claim::Leg { moves, .. } = c { moves.lamports -= 1 })),
        ("another agent before", with(&|c| if let Claim::Leg { before, .. } = c { before[0] ^= 1 })),
    ];
    for (what, c) in wrong {
        assert!(sent.check_node(&INSTANCE, &c).is_err(), "{what}");
    }
    // Two-shape ProvenKey composition: shapes[0] = SovereignBook, shapes[1] = companion book (e.g. notarized_call).
    let companion = [0x44, 0x45, 0x46, 0x47];
    let two_key = key_with_shapes(&l.terms, vec![shape.digest(), companion]);
    assert_ne!(two_key.bound_vk(), key(&l.terms, shape.digest()).bound_vk());
    let two_claim = Claim::Leg {
        tx: p.tx, key: ME, commitment: after.root(), moves: crate::solana_squared::step::Moves::lamports(gain as i64), before: s.root(), vk: two_key.bound_vk(), nonce: p.nonce, slot: p.slot,
    };
    let proved_two = l.prove_with_key(&INSTANCE, &two_claim, two_key.clone(), shape.clone(), [5; 32]).unwrap();
    let sent_two = crate::solana_squared::step::closing::ProgramCall::from_node_bytes(&proved_two.node_bytes().unwrap()).unwrap();
    sent_two.check_node(&INSTANCE, &two_claim).unwrap();
    // Single-shape key cannot prove a two-shape claim, and a key lacking shape.digest() is refused.
    assert!(l.prove(&INSTANCE, &two_claim, shape.clone(), [5; 32]).is_err());
    let wrong_shapes = key_with_shapes(&l.terms, vec![companion]);
    assert!(l.prove_with_key(&INSTANCE, &two_claim, wrong_shapes, shape, [5; 32]).is_err());
}

/// A1 + A2 controls: `provable` refuses any agent whose worst-case episode could outgrow `room()`,
/// accepts the exact largest admitted agent (which cranks inside `room()`), and `Mail`/`Cut` are
/// refused at and after the beacon's last slot (`2^depth - 1`).
#[test]
fn provable_enforces_room_bounds_and_beacon_end_of_life() {
    let base_t = terms();
    let base_m = mind();
    assert!(provable(&base_t, &base_m).is_ok());

    // A1: exceeding room, words, beacon depth, rule count, or acts per rule is refused.
    assert!(provable(&Terms { room: ROOM_LETTERS as u64 + 1, ..base_t.clone() }, &base_m).is_err());
    assert!(provable(&Terms { words: ROOM_WORDS as u64 + 1, ..base_t.clone() }, &base_m).is_err());
    assert!(provable(&Terms { beacon: Beacon { depth: ROOM_DEPTH + 1, ..base_t.beacon.clone() }, ..base_t.clone() }, &base_m).is_err());
    let one_rule = Rule { tag: Some(1), odds: 256, times: 1, does: vec![Does::Pay { to: Whom::Sender, lamports: Amount::Word(1) }] };
    assert!(provable(&base_t, &Mind::Reflex(vec![one_rule.clone(); ROOM_RULES + 1])).is_err());
    let too_many_acts = Rule { does: vec![Does::Pay { to: Whom::Sender, lamports: Amount::Lit(1) }; ROOM_ACTS + 1], ..one_rule };
    assert!(provable(&base_t, &Mind::Reflex(vec![too_many_acts])).is_err());

    // Opus A4: lapse below LEAST_TO_PROVE (including 0 and 1, which would block Crank) is refused.
    for bad_lapse in [0u64, 1, 2, super::super::LEAST_TO_PROVE - 1] {
        assert!(provable(&Terms { lapse: bad_lapse, ..base_t.clone() }, &base_m).is_err(), "lapse={bad_lapse} must be refused");
    }

    // Exact largest admitted episode (8 letters, 8 rules) fits `room()`.
    let e = largest().expect("largest admitted episode runs");
    let largest_counts = SemTileCounts::of(&e);
    println!("largest (8 letters, 8 rules): {largest_counts:?} vs room {:?}", room());
    assert!(largest_counts.fits(room()));

    // Opus A3: an act inside a crank that exceeds epoch_cap / reserve is refused inside actsProg
    // (producing no due, leaving treasury untouched) and agrees with Agent::step.
    {
        let mut t_cap = base_t.clone();
        t_cap.epoch_cap = 10_000;
        let big_rule = Rule { tag: Some(1), odds: 256, times: 9, does: vec![Does::Pay { to: Whom::Sender, lamports: Amount::Lit(50_000) }] };
        let m_cap = Mind::Reflex(vec![big_rule]);
        let s_cap = Agent { treasury: 3_000_000, ..Agent::new(m_cap) };
        let (s1, _) = s_cap.step(&t_cap, &wide(&ME), 2, &Host::default(), &mail(ALICE, &[1], 5_000)).unwrap();
        let (s2, _) = s1.step(&t_cap, &wide(&ME), 3, &Host::default(), &Move::Cut).unwrap();
        let crank_m = crank(4);
        let (s3, _) = s2.step(&t_cap, &wide(&ME), 5, &Host::default(), &crank_m).unwrap();
        assert!(s3.dues.is_empty(), "oversized act exceeding epoch_cap must be refused inside episode");
        assert_eq!(s3.spent, 0);
        let l_cap = AgentLeg { terms: t_cap, before: s2.clone(), action: crank_m, number: 6, receiver: None };
        let tx_cap = l_cap.action.asks(&wide(&ME), &s2, 6).unwrap().tx();
        let p_cap = Place { tx: tx_cap, nonce: 11, slot: 5, key: ME, inst: INSTANCE };
        l_cap.run_in_room(&p_cap).expect("SovereignBook matches refused act inside crank");
    }

    // Opus A3: mutating a live state word in the forged heap is refused for every one of the 7 move kinds.
    {
        let all = agents();
        let (w_slot, w_s, w_m) = &all[WOKEN];
        let after_woken = w_s.step(&base_t, &wide(&ME), *w_slot, &Host::default(), w_m).unwrap().0;
        let d0 = &after_woken.dues[0];
        let samples: Vec<(u64, Agent, Move)> = vec![
            all[0].clone(), // Fund
            all[1].clone(), // Mail
            all[5].clone(), // Cut
            all[EPISODE].clone(), // Crank
            all[12].clone(), // Pass
            (12, after_woken.clone(), Move::Collect { place: 0 }), // Collect
            (d0.last + 1, after_woken, Move::Lapse { place: 0 }), // Lapse
        ];
        for (slot, before_s, mv) in samples {
            let (l_m, p_m) = leg(&before_s, mv.clone(), slot);
            let (after_m, gain_m) = before_s.step(&l_m.terms, &wide(&ME), slot, &Host::default(), &mv).unwrap();
            let good_a = l_m.arena(&p_m, &after_m, gain_m).unwrap();
            assert!(forged(&l_m, &p_m, &after_m, gain_m, good_a.clone()), "valid {mv:?}");
            // Flip word 0 of terms (least) and word 0 of old agent (treasury) -> both must be refused.
            for idx in [0usize, 2 * OLD] {
                let mut bad_a = good_a.clone();
                bad_a[idx] ^= 1;
                assert!(!forged(&l_m, &p_m, &after_m, gain_m, bad_a), "mutated word {idx} accepted for {mv:?}");
            }
        }
    }

    // A2: beacon ends at 2^depth - 1; Mail and Cut are refused at `last_slot` both in Agent::step
    // and directly in the emitted SemVM program (forged heap bypassing Agent::step).
    let last = base_t.beacon.last_slot();
    assert_eq!(last, (1u64 << base_t.beacon.depth) - 1);
    let mut s = Agent { treasury: 3_000_000, ..Agent::new(base_m) };
    // Slot `last - 1` still has draw at `last`, so Mail and Cut succeed.
    let mail_m = mail(ALICE, &[1, 70_000], 5000);
    let (s_mail, mail_gain) = s.step(&base_t, &wide(&ME), last - 1, &Host::default(), &mail_m).unwrap();
    let (l_mail, p_mail_ok) = leg(&s, mail_m.clone(), last - 1);
    assert!(l_mail.run(&p_mail_ok).is_ok());
    let p_mail_bad = Place { slot: last, ..p_mail_ok };
    assert!(s.step(&base_t, &wide(&ME), last, &Host::default(), &mail_m).is_err());
    assert!(!forged(&l_mail, &p_mail_bad, &s_mail, mail_gain, l_mail.arena(&p_mail_bad, &s_mail, mail_gain).unwrap()), "forged Mail at last_slot must be refused by mailProg");

    s = s_mail;
    assert!(s.step(&base_t, &wide(&ME), last, &Host::default(), &Move::Cut).is_err());
    let (s_cut, cut_gain) = s.step(&base_t, &wide(&ME), last - 1, &Host::default(), &Move::Cut).unwrap();
    let (l_cut, p_cut_ok) = leg(&s, Move::Cut, last - 1);
    assert!(l_cut.run(&p_cut_ok).is_ok());
    // Forge a Cut whose cut.slot is `last`: bypasses Agent::step, must be refused by cutProg!
    let mut forged_cut_after = s_cut.clone();
    forged_cut_after.cut.as_mut().unwrap().slot = last;
    let p_cut_bad = Place { slot: last, ..p_cut_ok };
    assert!(!forged(&l_cut, &p_cut_bad, &forged_cut_after, cut_gain, l_cut.arena(&p_cut_bad, &forged_cut_after, cut_gain).unwrap()), "forged Cut at last_slot must be refused by cutProg");
}
