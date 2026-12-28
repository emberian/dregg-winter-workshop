// SPDX-License-Identifier: AGPL-3.0-or-later
//! A move of an agent as a proof that a batch's proof takes in (Lean `PanZk.Zkvm.SovereignBook`).
//!
//! The account's key is the bound key of this program's proofs and of the agent's terms ([`key`]). A run opens the terms and the agent's commitment, makes one move, and states the commitment after, the
//! lamports gained and the leg's place ([`Place`]). Lean `agentBook_sound`: an accepted run is a move of the agent by `Sovereign.step`, under the draw that the terms' own beacon has for the slot after a cut.
//!
//! **Which moves.** A letter, lamports, a cut, an episode of a reflex, an episode passed over, and a payment that is collected or goes back, for an agent of lamports alone ([`provable`]). An agent with a brain that comes with
//! its `verifier.desc` has its own program ([`super::brain_book`]). There is no program for the thought of another brain, an answered call, another mind, a cheaper brain and the moves of other assets: on a ledger whose claims are shown by proofs an agent makes none of them.

use std::sync::{Arc, OnceLock};

use super::digest::{self, high, low, luck, tag};
use super::{Agent, AgentLeg, Amount, Brain, Cut, Does, Due, Letter, Mind, Move, Rule, Terms, Way};
use crate::sem_vm::{SemExecution, SemOutcome, SemTileCounts, SemVmProgram, StateAbi};
use crate::solana_squared::step::claims::Claim;
use crate::solana_squared::step::closing::{Place, ProvenKey, ProvenLeg};
use crate::solana_squared::step::last_wire::{LastOpening, LastWireProof};
use crate::solana_squared::step::{Root, StepError, h, short, wide};
use crate::verifier_machine::Descriptor;

/// The directory of the program's proof shape, beside those of the rooms.
pub const SHAPE: &str = "agent";
const FUEL: u64 = 1 << 32;

/// The program, as Lean emits it.
pub fn book() -> &'static SemVmProgram {
    static BOOK: OnceLock<SemVmProgram> = OnceLock::new();
    BOOK.get_or_init(|| {
        let b = SemVmProgram::from_lean_state_book_bytes(include_bytes!("../../../../panzk-zkvm/artifacts/sem_vm/solana_squared_agent.semstate")).expect("the emitted book of an agent loads");
        assert_eq!(b.state_abi(), Some(StateAbi { nargs: 4, nouts: 17 }));
        b
    })
}

/// The key of an account of an agent under these terms, where the program's proofs have the shape named `shape`.
pub fn key(t: &Terms, shape: Root) -> ProvenKey {
    key_with_shapes(t, vec![shape])
}

/// The key of an account of an agent under these terms whose moves may be shown by any proof shape in `shapes`
/// (e.g. `shapes[0]` = base `SovereignBook`, `shapes[1]` = notarized call / quorum book).
pub fn key_with_shapes(t: &Terms, shapes: Vec<Root>) -> ProvenKey {
    ProvenKey { shapes, terms: t.root(), asset: 0 }
}

/// Whether the program has what an agent under these terms with this mind does — AND every possible episode fits within [`room`] (lamports alone, no promises, reflex within room bounds).
pub fn provable(t: &Terms, mind: &Mind) -> Result<(), String> {
    if !t.fits() || !t.suits(mind) {
        return Err("the agent's terms or mind do not fit".into());
    }
    if !t.asset_caps.is_empty() || !t.soon_vks.is_empty() || t.asks.is_some() {
        return Err("an agent whose moves are shown by proofs is of lamports alone: its terms name no other asset, no key of a promise and no price for a brain".into());
    }
    if t.room > ROOM_LETTERS as u64 || t.words > ROOM_WORDS as u64 || t.beacon.depth > ROOM_DEPTH {
        return Err(format!(
            "an agent whose moves are shown by proofs fits the proof room (room <= {ROOM_LETTERS}, words <= {ROOM_WORDS}, beacon depth <= {ROOM_DEPTH})"
        ));
    }
    if let Mind::Reflex(rules) = mind {
        if rules.len() > ROOM_RULES || rules.iter().any(|r| r.does.len() > ROOM_ACTS) {
            return Err(format!("a proved reflex has at most {ROOM_RULES} rules and {ROOM_ACTS} acts per rule"));
        }
        let odd = |d: &Does| matches!(d, Does::Ask { .. } | Does::Become { .. } | Does::Soon(_) | Does::PayVec { .. });
        if rules.iter().flat_map(|r| &r.does).any(odd) {
            return Err("an agent whose moves are shown by proofs has a mind that pays, writes and wakes: no program shows an answered call or a change of mind".into());
        }
        return Ok(());
    }
    Err("an agent whose moves are shown by proofs has a reflex: no program shows a brain's thought here".into())
}

/// The regions of the moves (Lean `moveC`).
fn region(m: &Move) -> Option<u64> {
    Some(match m {
        Move::Mail(_) => 2,
        Move::Fund { .. } => 3,
        Move::Cut => 4,
        Move::Crank { .. } => 5,
        Move::Pass => 6,
        Move::Collect { .. } => 7,
        Move::Lapse { .. } => 8,
        _ => return None,
    })
}

// The heap's first cells, two a block (Lean `cT` and those after it).
const TERMS: usize = 0;
const TX: usize = 14;
const AT: usize = 16;
const ME: usize = 18;
const INST: usize = 20;
const OLD: usize = 22;
const NEW: usize = 42;
const ARG: usize = 62;
const X: usize = 64;
const DRAW: usize = 72;
const ARG2: usize = 74;
const FREE: usize = 76;

pub(super) struct Heap(Vec<u64>);

impl Heap {
    /// One whose first `cells` cells are written by number.
    pub(super) fn of(cells: usize) -> Self {
        Heap(vec![0; 2 * cells])
    }

    pub(super) fn all(&mut self) -> &mut Vec<u64> {
        &mut self.0
    }

    pub(super) fn done(mut self) -> Vec<u64> {
        self.0.resize(self.0.len().next_multiple_of(4), 0);
        self.0
    }

    /// Write blocks from a fixed cell on.
    pub(super) fn at(&mut self, cell: usize, blocks: &[Root]) {
        self.0[2 * cell..2 * cell + 4 * blocks.len()].copy_from_slice(blocks.as_flattened());
    }

    /// Append words where a block may start, and return the cell.
    fn put(&mut self, words: &[u64]) -> u64 {
        self.0.resize(self.0.len().next_multiple_of(4), 0);
        let at = self.0.len() as u64 / 2;
        self.0.extend(words);
        at
    }

    pub(super) fn blocks(&mut self, blocks: &[Root]) -> u64 {
        self.put(blocks.as_flattened())
    }

    /// Words, one a cell.
    pub(super) fn words(&mut self, ws: &[u64]) -> u64 {
        self.put(&ws.iter().flat_map(|w| [*w, 0]).collect::<Vec<_>>())
    }
}

/// What an episode carries from one act to the next (Lean `Ep`), and the counts of its rules.
#[derive(Clone)]
struct Pass {
    memory: Vec<u64>,
    spent: u64,
    budget: u64,
    places: u64,
    done: u64,
    dues: Vec<Due>,
    wake: Option<u64>,
    next: Root,
}

impl Pass {
    fn blocks(&self) -> [Root; 5] {
        [digest::of_words(&self.memory), [self.spent, self.budget, self.places, self.done], digest::dues(&self.dues), digest::wake(self.wake), self.next]
    }

    /// Lean `Ep.act`, of what a rule does about `l`.
    fn act(&mut self, t: &Terms, c: &Cut, episode: u64, l: Option<&Letter>, d: &Does) {
        let (last, place) = (c.slot + t.lapse, self.done);
        let mut pay = |to: Option<super::Key>, n: u64, way: Way| {
            let Some(to) = to else { return };
            let fits = 0 < n && n <= self.budget && self.spent.checked_add(n).is_some_and(|s| s <= t.epoch_cap) && t.reserve <= self.budget - n && 0 < self.places;
            if fits {
                (self.spent, self.budget, self.places, self.done) = (self.spent + n, self.budget - n, self.places - 1, self.done + 1);
                self.dues.push(Due { to, lamports: n, way, last });
            }
        };
        let of = |n: &Amount| n.of(l);
        match d {
            Does::Pay { to, lamports } => pay(to.of(l), of(lamports), Way::Here),
            Does::Send { to, lamports } => pay(to.of(l), of(lamports), Way::Above),
            Does::Write { to, words, fee } => pay(to.of(l), of(fee), Way::Letter(words.clone())),
            Does::Ask { request, lamports } => pay(Some(*request), of(lamports), Way::Call(super::Ask { episode, place })),
            Does::Wake { after } => (self.wake, self.done) = (Some(c.slot + after.min(&super::HORIZON)), self.done + 1),
            Does::Become { mind } => (self.next, self.done) = (h(low(mind), high(mind, c.slot + t.delay)), self.done + 1),
            Does::Soon(_) | Does::PayVec { .. } => {}
        }
    }

    /// Lay out the rules for a thing with their counts before it, and go through them.
    fn thing(&mut self, heap: &mut Heap, rules: &[Rule], does: &[u64], t: &Terms, c: &Cut, episode: u64, l: Option<&Letter>, luck: u64) -> u64 {
        let rows: Vec<Root> = rules.iter().zip(does).zip(&self.memory).flat_map(|((r, at), m)| {
            let [head, what] = r.blocks();
            [head, what, [*m, *at, r.does.len() as u64, 0]]
        }).collect();
        let at = heap.blocks(&rows);
        let tag = l.map(|l| l.words.first().copied().unwrap_or(0));
        if let Some((j, r)) = rules.iter().enumerate().find(|(j, r)| r.tag == tag && self.memory.get(*j).is_some_and(|m| *m < r.times) && luck < r.odds) {
            r.does.iter().for_each(|d| self.act(t, c, episode, l, d));
            self.memory[j] += 1;
        }
        at
    }
}

impl AgentLeg {
    /// The words that the program reads (Lean `SovereignBook.Program`). `after` is the agent after the move, and `gain` the lamports.
    fn arena(&self, p: &Place, after: &Agent, gain: i128) -> Result<Vec<u64>, String> {
        let mut heap = self.arena_of(p, after, gain)?;
        if let Move::Crank { opening, .. } = &self.action {
            let c = self.before.cut.as_ref().ok_or("no episode is under way")?;
            let draw = self.terms.beacon.draw(c.slot + 1, opening)?;
            self.episode_heap_with(&mut heap, &wide(&p.key), opening, draw)?;
        }
        Ok(heap.done())
    }

    /// [`Self::arena`] without what an episode adds.
    fn arena_of(&self, p: &Place, after: &Agent, gain: i128) -> Result<Heap, String> {
        let (t, s) = (&self.terms, &self.before);
        let region = region(&self.action).ok_or("a move that no program shows")?;
        let me = wide(&p.key);
        let asks = self.action.asks(&me, s, self.number)?;
        let mut heap = Heap::of(FREE);
        heap.at(TERMS, &t.blocks());
        heap.at(TX, &[p.tx]);
        heap.at(AT, &[[p.nonce, p.slot, region, gain as i64 as u64]]);
        heap.at(ME, &[p.key]);
        heap.at(INST, &[p.inst]);
        heap.at(OLD, &s.blocks());
        heap.at(NEW, &after.blocks());
        let without = |heap: &mut Heap, place: u64| -> Result<(), String> {
            let d = usize::try_from(place).ok().and_then(|i| s.dues.get(i)).ok_or("no payment at this place")?;
            let list = heap.blocks(&s.dues.iter().map(Due::dg).collect::<Vec<_>>());
            heap.at(ARG, &[[list, s.dues.len() as u64, place, self.number]]);
            heap.at(X, &d.blocks());
            Ok(())
        };
        match &self.action {
            Move::Mail(l) => {
                let words = heap.words(&l.words);
                heap.at(ARG, &[[words, l.words.len() as u64, self.number, 0]]);
                heap.at(X, &l.blocks());
            }
            Move::Pass => heap.at(X, &s.cut.as_ref().ok_or("no episode is under way")?.blocks()),
            Move::Collect { place } => {
                without(&mut heap, *place)?;
                heap.at(DRAW, &[asks.salt]);
            }
            Move::Lapse { place } => without(&mut heap, *place)?,
            _ => {}
        }
        Ok(heap)
    }

    /// What the program reads of an episode whose draw is `draw`.
    fn episode_heap_with(&self, heap: &mut Heap, me: &super::Key, opening: &super::Opening, draw: Root) -> Result<(), String> {
        let (t, s) = (&self.terms, &self.before);
        let c = s.cut.as_ref().ok_or("no episode is under way")?;
        let Mind::Reflex(rules) = &s.mind else { return Err("no program shows a brain's thought here".into()) };
        if rules.len() != s.memory.len() {
            return Err("a reflex without a count for each rule".into());
        }
        let seed = short(&s.seed(t, me, c, &draw));
        heap.at(X, &c.blocks());
        heap.at(DRAW, &[draw]);
        // The beacon.
        let ways: Vec<u64> = opening.0.iter().map(|x| heap.blocks(&x.path)).collect();
        let rows: Vec<Root> = t.beacon.roots.iter().zip(&opening.0).zip(&ways).flat_map(|((r, x), at)| [*r, x.secret, [*at, 0, 0, 0]]).collect();
        let beacon = heap.blocks(&rows);
        // What the rules do, once, and then each letter with the rules' counts as it finds them.
        let does: Vec<u64> = rules.iter().map(|r| heap.blocks(r.does.iter().map(Does::blocks).collect::<Vec<_>>().as_flattened())).collect();
        let mut pass = Pass {
            memory: s.memory.clone(), spent: s.spent, budget: c.budget, places: c.places, done: 0, dues: s.dues.clone(),
            wake: if c.woke { None } else { s.wake_at }, next: digest::next(&s.next),
        };
        let mut states = pass.blocks().to_vec();
        let mut rows = Vec::with_capacity(4 * c.letters.len());
        for (i, l) in c.letters.iter().enumerate() {
            let words = heap.words(&l.words);
            let at = pass.thing(heap, rules, &does, t, c, s.episode, Some(l), luck(&seed, i as u64));
            rows.extend(l.blocks());
            rows.push([words, l.words.len() as u64, at, rules.len() as u64]);
            states.extend(pass.blocks());
        }
        let mut woken = 0;
        if c.woke {
            woken = pass.thing(heap, rules, &does, t, c, s.episode, None, luck(&seed, c.letters.len() as u64));
            states.extend(pass.blocks());
        }
        let letters = heap.blocks(&rows);
        let states = heap.blocks(&states);
        heap.at(ARG, &[[letters, c.letters.len() as u64, beacon, t.beacon.roots.len() as u64]]);
        heap.at(ARG2, &[[states, woken, rules.len() as u64, 0]]);
        Ok(())
    }

    /// Run the program on this move, as the leg at `p`. It states the agent after the move and the lamports that [`Agent::step`] says, or the leg is refused.
    pub fn run(&self, p: &Place) -> Result<SemExecution, String> {
        provable(&self.terms, &self.before.mind)?;
        if self.receiver.is_some() {
            return Err("a move of lamports has no receiving account beside".into());
        }
        let (after, gain) = self.before.step(&self.terms, &wide(&p.key), p.slot, &super::Host::default(), &self.action)?;
        let arena = self.arena(p, &after, gain)?;
        self.execute(p, &after, gain, arena)
    }

    /// [`Self::run`], within the room that a proof is made in.
    pub fn run_in_room(&self, p: &Place) -> Result<SemExecution, String> {
        let e = self.run(p)?;
        let counts = SemTileCounts::of(&e);
        if counts.fits(room()) { Ok(e) } else { Err(format!("an episode longer than its proof has room for: {counts:?}")) }
    }

    fn execute(&self, p: &Place, after: &Agent, gain: i128, arena: Vec<u64>) -> Result<SemExecution, String> {
        let e = book().execute_with_args(0, 0, 0, &self.terms.root(), FUEL, self.before.root(), arena).map_err(|e| format!("{e:?}"))?;
        let mut outs = vec![region(&self.action).ok_or("a move that no program shows")?, gain as i64 as u64, 0];
        outs.extend(p.outs());
        if e.statement.outcome != SemOutcome::Ok || e.statement.settled_root != after.root() || e.statement.outs != outs {
            return Err("the program does not take this move".into());
        }
        Ok(e)
    }

    /// [`Self::run_in_room`] of whichever program shows the moves of an agent with such a mind. `brain` is the agent's, of a crank.
    pub fn run_shown(&self, p: &Place, brain: Option<&Arc<Brain>>) -> Result<SemExecution, String> {
        if let Mind::Reflex(_) = self.before.mind {
            return self.run_in_room(p);
        }
        if self.receiver.is_some() {
            return Err("a move of lamports has no receiving account beside".into());
        }
        self.brain_run(p, brain)
    }

    /// Check the complete claim before taking this leg out of the set left to L1.
    pub fn check_shown(&self, inst: &Root, claim: &Claim, shape: Root, brain: Option<&Arc<Brain>>) -> Result<SemExecution, String> {
        let place = Place::of(inst, claim).ok_or("a claim that is no leg")?;
        let Claim::Leg { vk, before, commitment, moves, .. } = claim else { return Err("not an agent leg".into()) };
        if *vk != key(&self.terms, shape).bound_vk() || *before != self.before.root() {
            return Err("a leg of another account than this agent's".into());
        }
        let execution = self.run_shown(&place, brain)?;
        if execution.statement.settled_root != *commitment || *moves != crate::solana_squared::step::Moves::lamports(execution.statement.outs[1] as i64) {
            return Err("another agent post-state or payout".into());
        }
        Ok(execution)
    }

    /// The proof of the leg that `claim` is of, by whichever program shows the moves of an agent with such a mind. `shape` is that program's.
    pub fn prove_shown(&self, inst: &Root, claim: &Claim, shape: Descriptor, brain: Option<&Arc<Brain>>, entropy: [u8; 32]) -> Result<ProvenLeg, String> {
        if let Mind::Reflex(_) = self.before.mind {
            return self.prove(inst, claim, shape, entropy);
        }
        let key = key(&self.terms, shape.digest());
        let run = self.check_shown(inst, claim, shape.digest(), brain)?;
        let proof = LastWireProof::of(super::brain_book::book(), run, LastOpening::ROOM, super::brain_book::room(), entropy).map_err(|e| format!("{e:?}"))?;
        Ok(ProvenLeg { key, shape, proof })
    }

    /// The proof of the leg that `claim` is of, for a closing's lane of bound legs. `shape` is the installed descriptor, which the account's key names.
    pub fn prove(&self, inst: &Root, claim: &Claim, shape: Descriptor, entropy: [u8; 32]) -> Result<ProvenLeg, String> {
        let key = key(&self.terms, shape.digest());
        self.prove_with_key(inst, claim, key, shape, entropy)
    }

    /// Same as [`Self::prove`], under an explicit [`ProvenKey`] whose `shapes` include `shape.digest()` (e.g. two-shape composition with a companion `WitnessedCall` book).
    pub fn prove_with_key(&self, inst: &Root, claim: &Claim, key: ProvenKey, shape: Descriptor, entropy: [u8; 32]) -> Result<ProvenLeg, String> {
        let place = Place::of(inst, claim).ok_or("a claim that is no leg")?;
        if key.terms != self.terms.root() || key.asset != 0 || !key.shapes.contains(&shape.digest()) {
            return Err("a key that does not name this agent's terms and proof shape".into());
        }
        if !matches!(claim, Claim::Leg { vk, before, .. } if *vk == key.bound_vk() && *before == self.before.root()) {
            return Err("a leg of another account than this agent's".into());
        }
        let e = self.run_in_room(&place)?;
        let proof = LastWireProof::of(book(), e, LastOpening::ROOM, room(), entropy).map_err(|e| format!("{e:?}"))?;
        Ok(ProvenLeg { key, shape, proof })
    }
}

/// The largest run that has a room: see [`largest`].
pub fn room() -> &'static SemTileCounts {
    static ROOM: OnceLock<SemTileCounts> = OnceLock::new();
    ROOM.get_or_init(|| {
        let mut n = SemTileCounts::of(&largest().expect("the largest episode"));
        // The regions that an episode has no use for.
        for (x, least) in n.activations.iter_mut().zip([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 64]) {
            *x = least.max(*x);
        }
        n
    })
}

/// Letters of an episode, words of each, rules of a mind, acts per rule, and beacon depth that the room holds together.
pub const ROOM_LETTERS: usize = 8;
pub const ROOM_WORDS: usize = 16;
pub const ROOM_RULES: usize = 8;
pub const ROOM_ACTS: usize = 3;
pub const ROOM_DEPTH: u64 = 24;

/// An episode of [`ROOM_LETTERS`] letters and a wakeup, of a mind of [`ROOM_RULES`] rules of [`ROOM_ACTS`] word-indexed acts each, under a beacon of as many roots as terms name.
fn largest() -> Result<SemExecution, String> {
    let secret = |j: u64| super::Secret { secret: [j + 1, 7, 7, 7], path: vec![[j, 1, 2, 3]; ROOM_DEPTH as usize] };
    let opening = super::Opening((0..super::beacon::MOST_ROOTS as u64).map(secret).collect());
    let slot = 5;
    let root = |j: usize| {
        let s = &opening.0[j];
        let mut x = h(s.secret, tag(5, slot + 1, j as u64));
        let mut at = slot + 1;
        for y in &s.path {
            x = if at & 1 == 1 { h(*y, x) } else { h(x, *y) };
            at >>= 1;
        }
        x
    };
    let beacon = super::Beacon { depth: ROOM_DEPTH, roots: (0..opening.0.len()).map(root).collect() };
    let terms = Terms {
        least: 1, reserve: 0, epoch_cap: 1 << 60, epoch_slots: 1 << 40, bounty: 1, room: ROOM_LETTERS as u64, words: ROOM_WORDS as u64, lapse: 100, delay: 0, asset_caps: vec![], soon_vks: vec![], asks: None, beacon,
    };
    let me = [77; 4];
    let to = wide(&[78; 4]);
    let rule = |tag| Rule {
        tag, odds: 256, times: 1 << 40,
        does: vec![
            Does::Pay { to: super::Whom::Sender, lamports: Amount::Word(ROOM_WORDS as u64 - 1) },
            Does::Send { to: super::Whom::Lit(to), lamports: Amount::Word(ROOM_WORDS as u64 - 1) },
            Does::Write { to: super::Whom::Lit(to), words: vec![1; 4], fee: Amount::Word(ROOM_WORDS as u64 - 1) },
        ],
    };
    let mut rules: Vec<Rule> = (1..ROOM_RULES as u64).map(|n| rule(Some(n))).collect();
    rules.push(rule(None));
    let mut words = vec![5; ROOM_WORDS];
    words[0] = ROOM_RULES as u64 - 1;
    let mut agent = Agent { treasury: 1 << 50, wake_at: Some(1), ..Agent::new(Mind::Reflex(rules)) };
    let host = super::Host::default();
    let mut step = |slot: u64, m: Move| -> Result<(), String> {
        agent = agent.step(&terms, &wide(&me), slot, &host, &m)?.0;
        Ok(())
    };
    for _ in 0..ROOM_LETTERS {
        step(4, Move::Mail(Letter { sender: to, words: words.clone(), fee: 1 }))?;
    }
    step(slot, Move::Cut)?;
    let leg = AgentLeg { terms: terms.clone(), before: agent, action: Move::Crank { keeper: to, opening, shown: None }, number: 0, receiver: None };
    leg.run(&Place { tx: [1; 4], nonce: 3, slot: slot + 2, key: me, inst: [2; 4] })
}

pub fn shape_files() -> Result<Vec<(&'static str, String)>, StepError> {
    let e = largest().map_err(|_| StepError::Refused)?;
    Ok(LastWireProof::of(book(), e, LastOpening::ROOM, room(), [0; 32])?.files()?)
}

#[cfg(test)]
#[path = "book_tests.rs"]
mod tests;
