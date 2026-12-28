// SPDX-License-Identifier: AGPL-3.0-or-later
//! Differential and negative book-level tests for `SovereignBrainBook` (`Mind::Vk` + two-asset `PayVec`).

use std::path::Path;
use std::sync::Arc;

use super::super::{AssetCap, AssetVault, Host, Shown};
use super::*;
use crate::solana_squared::step::tx_of;

const ME: Root = [0xa9e47, 1, 2, 3];
const ALICE: Root = [0xa11ce, 4, 5, 6];
const INSTANCE: Root = [12, 13, 14, 15];

fn artifacts_dir() -> &'static Path {
    Path::new(concat!(env!("CARGO_MANIFEST_DIR"), "/../panzk-zkvm/artifacts"))
}

/// Non-deterministic `.slbc` refusal (`OneThought` gate): construct a COMPLETE, hiding-compatible
/// `.slbc` + `.slrn` that passes `LoadedSlabCircuit::run` and `hiding::files` cleanly, where
/// output wire `public[26]` is constrained only by the tautology `(u & u64::MAX) ^ u = 0` (2^64
/// valid solutions, matching Lean `nondetTautologyCircuit`). `check_circuit_unique_outputs` MUST
/// refuse it specifically on `"OneThought"`!
#[test]
fn nondeterministic_brain_circuit_refused_by_one_thought_gate() {
    use dsig_slab::word_ops::ShiftOp;
    use crate::solana_squared::bounty_hunter::{Def, Kind};

    let brain = HidingBrain::load_rebalancer(artifacts_dir()).expect("rebalancer brain artifacts");
    let mut c = SlbcCircuit::decode(&brain.slbc).unwrap();
    c.words = BRAIN_PUB_WORDS as u32;
    c.public = (0..BRAIN_PUB_WORDS as u32).collect();
    c.rows.clear();
    // Row 0: tautology `(w26 & u64::MAX) ^ w26 = 0` — satisfied by EVERY 64-bit value of w26!
    c.rows.push(SlbcRow([
        Form { k: 0, terms: vec![(BRAIN_IN_WORDS as u32, ShiftOp::Id)] },
        Form { k: u64::MAX, terms: vec![] },
        Form { k: 0, terms: vec![(BRAIN_IN_WORDS as u32, ShiftOp::Id)] },
    ]));
    // Rows 1..18: fix outputs 27..44 to 0 cleanly.
    let mut defs = Vec::new();
    for k in 1..BRAIN_OUT_WORDS {
        let w = (BRAIN_IN_WORDS + k) as u32;
        let row_idx = c.rows.len() as u32;
        c.rows.push(SlbcRow([
            Form { k: 0, terms: vec![] },
            Form { k: 0, terms: vec![] },
            Form { k: 0, terms: vec![(w, ShiftOp::Id)] },
        ]));
        defs.push(Def::Word { kind: Kind::Row, x: w, row: row_idx });
    }
    let slbc = c.encode();
    let order = SlrnOrder {
        inputs: (0..BRAIN_IN_WORDS as u32).map(|i| (i, i)).collect(),
        defs,
    };
    let slrn = order.encode(&c);

    // Pre-verify that `slbc` + `slrn` is valid for BOTH `hiding::files` AND `LoadedSlabCircuit::run`!
    let loaded = LoadedSlabCircuit::from_slbc_bytes(&slbc).expect("valid SLBC");
    hiding::files(&loaded, BRAIN_CTX_BYTES).expect("hiding-compatible SLBC");
    loaded.run(&slrn, &[0u64; BRAIN_IN_WORDS]).expect("complete SLRN runs cleanly");

    // Now the bit-causal gate MUST reject specifically for violating `OneThought` on output 0 (wire 26)!
    let err = check_circuit_unique_outputs(&slbc, &slrn).unwrap_err();
    assert!(
        err.contains("OneThought"),
        "expected specific OneThought refusal (not an SLRN error), got: {err}"
    );
}

/// Cryptographic binding of `verifier.desc` to `.slbc` at registration (`HidingBrain::load`):
/// pairing brain A's circuit (`rebalancer.slbc` + `rebalancer.slrn`) with brain B's descriptor
/// (`agent-rebalancer-alt/verifier.desc`) MUST be refused at `HidingBrain::load`!
#[test]
fn mismatched_brain_descriptor_refused_at_load() {
    let dir = artifacts_dir();
    let a = HidingBrain::load_rebalancer(dir).expect("rebalancer loads");
    let b = HidingBrain::load_rebalancer_alt(dir).expect("rebalancer_alt loads");
    assert_ne!(a.pin(), b.pin());
    let err = HidingBrain::load(&dir.join("sem_vm/verifier"), a.slbc.clone(), a.slrn.clone(), b.desc_bytes.clone()).unwrap_err();
    assert!(
        err.contains("verifier.desc") || err.contains("TransparentMachine") || err.contains("descriptor"),
        "expected mismatched descriptor refusal, got: {err}"
    );
}

fn host(brains: &[&Arc<Brain>]) -> Host {
    Host { brains: brains.iter().map(|b| (b.digest(), (*b).clone())).collect(), ..Host::default() }
}

/// A leg in the transaction that its move asks for.
fn placed(l: &AgentLeg, slot: u64, nonce: u64) -> Place {
    let asks = l.action.asks(&wide(&ME), &l.before, l.number).unwrap();
    Place { tx: tx_of(&asks.salt, &asks.exits, asks.touched.iter().map(short)), nonce, slot, key: ME, inst: INSTANCE }
}

/// The book makes every move that it has a region for as [`Agent::step`] does, with a real proof of the brain's thought and payments of two other assets. The controls give the program words that no
/// receiver would let through.
#[test]
fn the_book_makes_the_moves_of_an_agent_with_a_brain() {
    let load = |b: Result<HidingBrain, String>| Arc::new(Brain::of(b.expect("an emitted brain")));
    let (brain, alt) = (load(HidingBrain::load_rebalancer(artifacts_dir())), load(HidingBrain::load_rebalancer_alt(artifacts_dir())));
    assert_ne!(brain.digest(), alt.digest());
    // Its parts are all that a node keeps and sends of it.
    let (first, second) = brain.parts();
    assert!(first.starts_with(super::super::brain::HIDING));
    assert!(!second.is_empty());
    assert!(Brain::load(first.to_vec(), second.to_vec()).is_err(), "a peer cannot install a verifier");

    let trees: Vec<_> = (0..2).map(|j| BeaconTree::new([j + 1; 4], 7, j)).collect();
    let open = |slot: u64| Opening(trees.iter().map(|t| t.open(slot).unwrap()).collect());
    let cap = |asset, reserve, epoch_cap| AssetCap { asset, reserve, epoch_cap };
    let terms = Terms {
        least: 5_000, reserve: 1_000_000, epoch_cap: 500_000, epoch_slots: 100, bounty: 10_000, room: 8, words: 8, lapse: 50, delay: 20,
        asset_caps: vec![cap(7, 100, 500), cap(8, 200, 600)], soon_vks: vec![], asks: None, beacon: Beacon { depth: 7, roots: trees.iter().map(BeaconTree::root).collect() },
    };
    let mind = Mind::Vk(brain.digest());
    provable(&terms, &mind, Some(&brain)).unwrap();
    assert!(provable(&terms, &mind, Some(&alt)).is_err() && provable(&terms, &Mind::Vk(Brain::letters().digest()), Some(Brain::letters())).is_err());
    let asks = Terms { asks: Some(super::super::BrainAsks { reward: 1_000, weights: Default::default() }), ..terms.clone() };
    assert!(provable(&asks, &mind, Some(&brain)).unwrap_err().contains("BrainAsks"));

    let vault = |asset, treasury, spent| AssetVault { asset, treasury, spent };
    let first = Agent { treasury: 1_500_000, asset_vaults: vec![vault(7, 1_000, 0), vault(8, 1_200, 0)], ..Agent::new(mind) };
    let h = host(&[&brain]);
    let leg = |before: &Agent, action, number| AgentLeg { terms: terms.clone(), before: before.clone(), action, number, receiver: None };
    // Each move: what the program says is what the step says.
    let go = |before: &Agent, slot: u64, m: Move| {
        let l = leg(before, m, slot);
        let of = matches!(l.action, Move::Crank { .. }).then_some(&brain);
        l.run_shown(&placed(&l, slot, slot), of).unwrap_or_else(|e| panic!("{:?}: {e}", l.action));
        before.step(&terms, &wide(&ME), slot, &h, &l.action).unwrap()
    };
    let mail = |lamports| Move::Mail(Letter { sender: wide(&ALICE), words: vec![1, 187_420_000, lamports], fee: 5_000 });
    let crank = |s: &Agent, slot: u64, b: &Host| {
        let opening = open(s.awaits().unwrap());
        let shown = s.prove(&terms, &wide(&ME), slot, &opening, b).unwrap();
        Move::Crank { keeper: wide(&ALICE), opening, shown }
    };
    let (s, gain) = go(&first, 1, Move::Fund { from: wide(&ALICE), lamports: 500_000 });
    assert_eq!((s.treasury, gain), (2_000_000, 500_000));
    let funded = s.clone();
    let (s, _) = go(&s, 2, mail(100_000));
    let (cut, gain) = go(&s, 3, Move::Cut);
    assert_eq!(gain, 0);
    let made = crank(&cut, 5, &h);
    let (after, gain) = go(&cut, 5, made.clone());
    assert_eq!((gain, after.treasury, after.spent, after.episode, &after.memory[..]), (-5_000, 1_900_000, 100_000, 1, &[1, 187_420_000][..]));
    assert_eq!((after.dues.len(), after.asset_dues.len()), (1, 2));
    assert_eq!(after.asset_vaults, [vault(7, 750, 250), vault(8, 800, 400)]);
    assert_eq!(go(&after, 6, Move::Collect { place: 0 }).1, -100_000);
    assert_eq!(go(&after, 54, Move::Lapse { place: 0 }).0.treasury, 2_000_000);
    assert_eq!(go(&cut, 54, Move::Pass).0.cut, None);
    // Memory in the prompt, and an episode over the epoch's cap: the deed is refused and the episode is made.
    let (s, _) = go(&after, 7, mail(900_000));
    let (big, _) = go(&s, 8, Move::Cut);
    let (refused, _) = go(&big, 10, crank(&big, 10, &h));
    assert_eq!((refused.dues.len(), refused.treasury, refused.spent), (1, after.treasury, after.spent));

    // A keeper that shows the same proof with other words, no proof, or another brain's: no receiver takes it.
    let step = |m: &Move| cut.step(&terms, &wide(&ME), 5, &host(&[&brain, &alt]), m);
    let Move::Crank { keeper, opening, shown: Some(shown) } = made.clone() else { unreachable!() };
    let with = |f: &dyn Fn(&mut Shown)| { let mut x = shown.clone(); f(&mut x); Move::Crank { keeper, opening: opening.clone(), shown: Some(x) } };
    assert!(step(&made).is_ok());
    assert!(step(&with(&|x| x.words[8] += 1)).is_err() && step(&with(&|x| x.proof.truncate(100))).is_err());
    let others = { let s = Agent { mind: Mind::Vk(alt.digest()), ..cut.clone() }; crank(&s, 5, &host(&[&alt])) };
    assert!(step(&others).is_err());
    // The proof is of this episode: of the one of another slot, letters and seed it says nothing.
    let later = { let s = funded.step(&terms, &wide(&ME), 2, &h, &mail(100_000)).unwrap().0; s.step(&terms, &wide(&ME), 4, &h, &Move::Cut).unwrap().0 };
    assert!(later.step(&terms, &wide(&ME), 6, &h, &Move::Crank { keeper, opening: open(5), shown: Some(shown.clone()) }).is_err());

    // The program alone. An agent after it that took more than its terms let it, in lamports or in another asset, and another draw.
    let l = leg(&cut, made.clone(), 5);
    let (p, arena) = (placed(&l, 5, 5), |after: &Agent| l.brain_arena(&placed(&l, 5, 5), after, gain, Some(&brain)).unwrap());
    assert!(l.brain_execute(&p, &after, gain, arena(&after)).is_ok());
    let mut more = after.clone();
    (more.treasury, more.spent) = (more.treasury - 400_001, more.spent + 400_001);
    more.dues[0].lamports += 400_001;
    assert!(l.brain_execute(&p, &more, gain, arena(&more)).is_err());
    let mut more = after.clone();
    more.asset_vaults[0] = vault(7, 499, 501);
    more.asset_dues[0].deltas[0].1 = 501;
    assert!(l.brain_execute(&p, &more, gain, arena(&more)).is_err());
    let mut bad = arena(&after);
    bad[2 * C_DRAW] ^= 1;
    assert!(l.brain_execute(&p, &after, gain, bad).is_err());
    // The proof generated from a different pre-state already fails native
    // verification: the mind itself contributes to the seed.
    let wrong_seed = leg(&cut, others, 5);
    assert!(wrong_seed.brain_arena(&p, &after, gain, Some(&alt)).is_err());

    // Isolate the VM pin check. Both policies agree below both thresholds.
    // Prove that very same public statement with the other circuit, keeping
    // the original mind, seed, expected state, slot and payment unchanged.
    let low_letter = Move::Mail(Letter { sender: wide(&ALICE), words: vec![1, 42, 100_000], fee: 5_000 });
    let (waiting, _) = go(&funded, 2, low_letter);
    let (quiet, _) = go(&waiting, 3, Move::Cut);
    let original = crank(&quiet, 5, &h);
    let (expected, reward) = go(&quiet, 5, original.clone());
    let Move::Crank { keeper, opening, shown: Some(valid) } = original else { unreachable!() };
    let c = quiet.cut.as_ref().unwrap();
    let draw = terms.beacon.draw(c.slot + 1, &opening).unwrap();
    let me = wide(&ME);
    let prompt = super::super::Prompt { me: &me, agent: &quiet, cut: c, draw, seed: quiet.seed(&terms, &me, c, &draw) };
    let alternate = alt.prove_episode(&prompt).unwrap();
    assert_eq!(alternate.words, valid.words);
    alt.thought(&prompt, &alternate).unwrap();
    let wrong = leg(&quiet, Move::Crank { keeper, opening, shown: Some(alternate) }, 5);
    let place = placed(&wrong, 5, 5);
    let arena = wrong.brain_arena(&place, &expected, reward, Some(&alt)).unwrap();
    assert!(wrong.brain_execute(&place, &expected, reward, arena).is_err());
}
