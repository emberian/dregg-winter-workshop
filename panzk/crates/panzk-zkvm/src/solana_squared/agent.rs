// SPDX-License-Identifier: AGPL-3.0-or-later
//! Agents that nobody has the key of, and that anybody can run (Lean `PanZk.Zkvm.SovereignAgent` and `SovereignReflex`, definition by definition).
//!
//! The account's key is its [`Terms`]. No secret goes with it, and no other key can take its place. Its commitment is of an [`Agent`]: the mind, the memory,
//! the letters that wait, the money and what is owed. A leg is one [`Move`], which every receiver makes itself.
//!
//! * [`Move::Mail`]: a letter with a fee. The sender's account pays it in the same transaction, whose digest has the letter's words ([`Move::asks`]): so the
//!   signature on the payment is the signature under the letter.
//! * [`Move::Cut`]: anybody cuts off the letters that wait, with all else that the episode reads. Nothing that anybody does later changes it.
//! * [`Move::Crank`]: from the second block after the cut, anybody makes the episode, and has the letters' fees for it. Its seed is of the cut and of the draw of
//!   the first block after it. There is no other seed, so there is one outcome (Lean `episode_output_unique`) and nothing to dispute. A [`Mind::Reflex`] is run by every
//!   receiver. A [`Mind::Vk`] is a brain ([`brain`]) that the keeper runs, and receivers check its proof.
//! * [`Move::Pass`]: an episode that nobody proved in [`Terms::lapse`] slots is over, with nothing done.
//! * [`Move::Fulfil`]: money that an episode set aside for a call of a service outside is for whoever shows a receipt of it ([`call`]), and the answer is a letter.
//!   Each call has a number of its own ([`Ask`]), which the notary signs with the session, so a receipt pays once and calls are answered in any order.
//! * [`Move::Collect`]: a payment that an episode decided on leaves: to an account here whose holder signs for it, to an address on L1, or with a letter to another agent.
//!   One that nobody collects goes back ([`Move::Lapse`]).
//! * [`Move::Adopt`]: the mind that an episode chose is put in, some slots after.
//!
//! What the acts of an episode may spend is decided by the linked `spend64` of `SovereignSpend.lean`: the reserve and the epoch's cap hold whatever the mind is.
//!
//! **What the draw is worth.** A producer knows whether it won a slot before the others do, and can keep the block to itself. So whoever has a part of the stake can
//! pass over some draws, each at the price of a block.

use std::collections::BTreeMap;
use std::sync::Arc;

use dsig_solana_wire::ledger_run::Crossing;

use super::step::{LIMIT, Root, short, tx_of, wide};
use super::{Digest, Key, LegStatement, NATIVE};
use crate::bushel_host::digest50;

pub mod brain;
pub mod call;
pub use brain::{Brain, Shown};

// Compiled from panzk/lean/PanZk/Zkvm/SovereignSpend.lean by build.rs: `spend64_iff` says that it is Lean `SpendOk`, and `admits_eq_spend64` that it is what admits an act. The other two are what an
// accepted spend leaves (`spend64_after`).
unsafe extern "C" {
    /// 0 accepts, 1 is the epoch's cap, 2 what the treasury has, 3 its reserve.
    pub(crate) safe fn dww_agent_spend(epoch_spent: u64, proposed: u64, max_epoch_spend: u64, vault_free: u64, floor_reserve: u64) -> u8;
    pub(crate) safe fn dww_agent_spent_after(epoch_spent: u64, proposed: u64) -> u64;
    pub(crate) safe fn dww_agent_free_after(vault_free: u64, proposed: u64) -> u64;
}

/// Bytes of a reflex, at most. It is in every leg.
pub const MOST_MIND: usize = 1 << 12;
/// Letters that wait and payments, at most: a seed has a byte for each and one for the wakeup.
pub const MOST_ROOM: u64 = 48;
pub const MOST_WORDS: u64 = 64;
/// The least slots for an episode that needs a proof.
const LEAST_TO_PROVE: u64 = 16;
/// Wakeups, payments and changes of mind are no further off than this.
const HORIZON: u64 = 1 << 32;

/// What an agent is for good.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Terms {
    /// The least fee of a letter.
    pub least: u64,
    /// Lamports of the treasury that no act takes.
    pub reserve: u64,
    /// What the agent may spend in an epoch, and the slots of one.
    pub epoch_cap: u64,
    pub epoch_slots: u64,
    /// What it pays for an episode that no letter pays for.
    pub bounty: u64,
    /// Letters that wait, and payments that nobody has collected, at most.
    pub room: u64,
    /// Words of a letter, and of the memory, at most.
    pub words: u64,
    /// Slots after its cut in which a payment can be collected before it may go back.
    pub lapse: u64,
    /// Slots from an episode's cut until the mind that it chose can be put in.
    pub delay: u64,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Letter {
    pub sender: Key,
    pub words: Vec<u64>,
    pub fee: u64,
}

/// What a thought asks for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Act {
    Pay { to: Key, lamports: u64 },
    Send { to: Key, lamports: u64 },
    Write { to: Key, words: Vec<u64>, fee: u64 },
    Wake { after: u64 },
    Become { mind: Digest },
    /// A call of the tool plan's intent of this number (Lean `toolEpisode`).
    Tool { intent: u64 },
    /// Lamports for whoever shows a receipt of the call with this digest ([`call::Call`]).
    Ask { request: Digest, lamports: u64 },
}

/// The number of a call: the episode that asked for it, and its place among that episode's acts. An agent never has two calls of one number (Lean `Good.apart`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ask {
    pub episode: u64,
    pub place: u64,
}

/// What a receipt says: the call with the digest `request` was made for the number `ask`, by whom, and what the answer was.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Answer {
    pub request: Digest,
    pub ask: Ask,
    pub keeper: Key,
    pub words: Vec<u64>,
}

/// How a payment leaves the account.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Way {
    Here,
    Above,
    Letter(Vec<u64>),
    /// For a receipt of the call that [`Due::to`] is the digest of, made for this number.
    Call(Ask),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Due {
    pub to: Key,
    pub lamports: u64,
    pub way: Way,
    /// After this slot it may go back.
    pub last: u64,
}

/// All that an episode reads beside the mind and the memory, as it was when the letters were cut off.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Cut {
    pub slot: u64,
    pub letters: Vec<Letter>,
    pub woke: bool,
    pub reward: u64,
    pub budget: u64,
    pub places: u64,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Amount {
    Lit(u64),
    /// The word of the letter at this place.
    Word(u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Whom {
    Sender,
    Lit(Key),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Does {
    Pay { to: Whom, lamports: Amount },
    Send { to: Whom, lamports: Amount },
    Write { to: Whom, words: Vec<u64>, fee: Amount },
    Wake { after: u64 },
    Become { mind: Digest },
    Tool { intent: u64 },
    Ask { request: Digest, lamports: Amount },
}

/// What a reflex does about the letters whose first word is `tag`, or about a wakeup.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Rule {
    pub tag: Option<u64>,
    /// Chances of 256.
    pub odds: u64,
    /// How often it fires, at most.
    pub times: u64,
    pub does: Vec<Does>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Mind {
    /// Rules that every receiver runs itself.
    Reflex(Vec<Rule>),
    /// The key of a brain ([`Brain::digest`]), whose thoughts are shown with a proof.
    Vk(Digest),
}

impl Default for Mind {
    fn default() -> Self {
        Mind::Reflex(vec![])
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Agent {
    pub mind: Mind,
    pub memory: Vec<u64>,
    /// Episodes made.
    pub episode: u64,
    pub inbox: Vec<Letter>,
    pub cut: Option<Cut>,
    pub treasury: u64,
    /// The epoch of the last cut, and what was spent in it.
    pub epoch: u64,
    pub spent: u64,
    pub wake_at: Option<u64>,
    pub dues: Vec<Due>,
    /// The mind it chose, and from which slot on it can be put in.
    pub next: Option<(Digest, u64)>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Move {
    Mail(Letter),
    Fund { from: Key, lamports: u64 },
    Cut,
    /// `keeper` has the reward. `shown` is a brain's thought; of a reflex there is nothing to show.
    Crank { keeper: Key, shown: Option<Shown> },
    /// Nobody proved the episode in time.
    Pass,
    /// `keeper` shows a receipt of a call ([`call::Call::with`]), and has what was set aside for it.
    Fulfil { keeper: Key, receipt: Receipt },
    Collect { place: u64 },
    Lapse { place: u64 },
    /// The next mind begins with the memory that the last one left: a reflex reads the first words as the counts of its rules.
    Adopt(Mind),
}

/// Bytes as they are.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Receipt(pub Vec<u8>);

// --- Bytes ---

trait Bytes: Sized {
    fn put(&self, b: &mut Vec<u8>);
    fn take(b: &mut &[u8]) -> Option<Self>;
}

impl Bytes for u64 {
    fn put(&self, b: &mut Vec<u8>) {
        b.extend(self.to_le_bytes());
    }

    fn take(b: &mut &[u8]) -> Option<Self> {
        let (n, rest) = b.split_first_chunk()?;
        *b = rest;
        Some(u64::from_le_bytes(*n))
    }
}

impl Bytes for Digest {
    fn put(&self, b: &mut Vec<u8>) {
        b.extend(self);
    }

    fn take(b: &mut &[u8]) -> Option<Self> {
        let (d, rest) = b.split_first_chunk()?;
        *b = rest;
        Some(*d)
    }
}

impl<T: Bytes> Bytes for Vec<T> {
    fn put(&self, b: &mut Vec<u8>) {
        (self.len() as u64).put(b);
        self.iter().for_each(|x| x.put(b));
    }

    fn take(b: &mut &[u8]) -> Option<Self> {
        // Each has a word at least.
        let n = usize::try_from(u64::take(b)?).ok().filter(|n| *n <= b.len() / 8)?;
        (0..n).map(|_| T::take(b)).collect()
    }
}

impl Bytes for Receipt {
    fn put(&self, b: &mut Vec<u8>) {
        (self.0.len() as u64).put(b);
        b.extend(&self.0);
    }

    fn take(b: &mut &[u8]) -> Option<Self> {
        let n = usize::try_from(u64::take(b)?).ok()?;
        let (x, rest) = b.split_at_checked(n)?;
        *b = rest;
        Some(Receipt(x.to_vec()))
    }
}

impl Bytes for Shown {
    fn put(&self, b: &mut Vec<u8>) {
        self.words.put(b);
        (self.proof.len() as u64).put(b);
        b.extend(&self.proof);
    }

    fn take(b: &mut &[u8]) -> Option<Self> {
        Some(Shown { words: Vec::take(b)?, proof: Receipt::take(b)?.0 })
    }
}

impl<T: Bytes> Bytes for Option<T> {
    fn put(&self, b: &mut Vec<u8>) {
        u64::from(self.is_some()).put(b);
        self.iter().for_each(|x| x.put(b));
    }

    fn take(b: &mut &[u8]) -> Option<Self> {
        match u64::take(b)? {
            0 => Some(None),
            1 => Some(Some(T::take(b)?)),
            _ => None,
        }
    }
}

impl<A: Bytes, B: Bytes> Bytes for (A, B) {
    fn put(&self, b: &mut Vec<u8>) {
        self.0.put(b);
        self.1.put(b);
    }

    fn take(b: &mut &[u8]) -> Option<Self> {
        Some((A::take(b)?, B::take(b)?))
    }
}

impl Bytes for bool {
    fn put(&self, b: &mut Vec<u8>) {
        u64::from(*self).put(b);
    }

    fn take(b: &mut &[u8]) -> Option<Self> {
        match u64::take(b)? {
            0 => Some(false),
            1 => Some(true),
            _ => None,
        }
    }
}

/// The bytes of a structure are its fields' in order, and of a case its number's and then its fields'.
macro_rules! bytes {
    (struct $t:ident { $($f:ident),* }) => {
        impl Bytes for $t {
            fn put(&self, b: &mut Vec<u8>) {
                $(self.$f.put(b);)*
            }

            fn take(b: &mut &[u8]) -> Option<Self> {
                Some($t { $($f: Bytes::take(b)?),* })
            }
        }
    };
    (enum $t:ident { $($n:literal => $c:ident $({ $($f:ident),* })? $(($x:ident))?),* }) => {
        impl Bytes for $t {
            fn put(&self, b: &mut Vec<u8>) {
                match self {
                    $($t::$c $({ $($f),* })? $(($x))? => {
                        u64::put(&$n, b);
                        $($($f.put(b);)*)?
                        $($x.put(b);)?
                    })*
                }
            }

            fn take(b: &mut &[u8]) -> Option<Self> {
                Some(match u64::take(b)? {
                    $($n => $t::$c $({ $($f: Bytes::take(b)?),* })? $(({ let $x = Bytes::take(b)?; $x }))?,)*
                    _ => return None,
                })
            }
        }
    };
}

bytes!(struct Terms { least, reserve, epoch_cap, epoch_slots, bounty, room, words, lapse, delay });
bytes!(struct Letter { sender, words, fee });
bytes!(enum Way { 0 => Here, 1 => Above, 2 => Letter(words), 3 => Call(ask) });
bytes!(struct Ask { episode, place });
bytes!(enum Act {
    0 => Pay { to, lamports }, 1 => Send { to, lamports }, 2 => Write { to, words, fee }, 3 => Wake { after }, 4 => Become { mind }, 5 => Tool { intent },
    6 => Ask { request, lamports }
});
bytes!(struct Outcome { seed, memory, acts, refused });
bytes!(struct Episode { number, letters, woke, reward, outcome, proof, places });
bytes!(struct Due { to, lamports, way, last });
bytes!(struct Cut { slot, letters, woke, reward, budget, places });
bytes!(enum Amount { 0 => Lit(n), 1 => Word(k) });
bytes!(enum Whom { 0 => Sender, 1 => Lit(k) });
bytes!(enum Does {
    0 => Pay { to, lamports }, 1 => Send { to, lamports }, 2 => Write { to, words, fee }, 3 => Wake { after }, 4 => Become { mind }, 5 => Tool { intent },
    6 => Ask { request, lamports }
});
bytes!(struct Rule { tag, odds, times, does });
bytes!(struct Agent { mind, memory, episode, inbox, cut, treasury, epoch, spent, wake_at, dues, next });
bytes!(enum Move {
    0 => Mail(l), 1 => Fund { from, lamports }, 2 => Cut, 3 => Crank { keeper, shown }, 4 => Collect { place }, 5 => Lapse { place }, 6 => Adopt(m), 7 => Pass,
    8 => Fulfil { keeper, receipt }
});

impl Bytes for Mind {
    fn put(&self, b: &mut Vec<u8>) {
        match self {
            Mind::Reflex(r) => {
                0u64.put(b);
                r.put(b);
            }
            Mind::Vk(d) => {
                1u64.put(b);
                d.put(b);
            }
        }
    }

    fn take(b: &mut &[u8]) -> Option<Self> {
        let whole = b.len();
        let m = if bool::take(b)? { Mind::Vk(Digest::take(b)?) } else { Mind::Reflex(Vec::take(b)?) };
        (whole - b.len() <= MOST_MIND).then_some(m)
    }
}

fn bytes_of(x: &impl Bytes) -> Vec<u8> {
    let mut b = Vec::new();
    x.put(&mut b);
    b
}

/// All of `b`.
fn whole<T: Bytes>(mut b: &[u8]) -> Option<T> {
    T::take(&mut b).filter(|_| b.is_empty())
}

/// The bytes of what goes over a wire, and back.
macro_rules! wire {
    ($($t:ident)*) => { $(impl $t {
        pub fn to_bytes(&self) -> Vec<u8> {
            bytes_of(self)
        }

        pub fn from_bytes(b: &[u8]) -> Option<Self> {
            whole(b)
        }
    })* };
}
wire!(Terms Mind Agent Shown Episode);

// --- The mind ---

impl Amount {
    fn of(&self, l: Option<&Letter>) -> u64 {
        match self {
            Amount::Lit(n) => *n,
            Amount::Word(k) => l.and_then(|l| l.words.get(usize::try_from(*k).ok()?)).copied().unwrap_or(0),
        }
    }
}

impl Whom {
    fn of(&self, l: Option<&Letter>) -> Option<Key> {
        match self {
            Whom::Sender => l.map(|l| l.sender),
            Whom::Lit(k) => Some(*k),
        }
    }
}

impl Does {
    fn act(&self, l: Option<&Letter>) -> Option<Act> {
        Some(match self {
            Does::Pay { to, lamports } => Act::Pay { to: to.of(l)?, lamports: lamports.of(l) },
            Does::Send { to, lamports } => Act::Send { to: to.of(l)?, lamports: lamports.of(l) },
            Does::Write { to, words, fee } => Act::Write { to: to.of(l)?, words: words.clone(), fee: fee.of(l) },
            Does::Wake { after } => Act::Wake { after: *after },
            Does::Become { mind } => Act::Become { mind: *mind },
            Does::Tool { intent } => Act::Tool { intent: *intent },
            Does::Ask { request, lamports } => Act::Ask { request: *request, lamports: lamports.of(l) },
        })
    }
}

impl Mind {
    pub fn digest(&self) -> Digest {
        digest50(b"solana-squared.agent-mind/v1", &[&self.to_bytes()])
    }
}

/// The memory after a reflex, and the acts (Lean `Reflex.think`).
fn reflex(rules: &[Rule], memory: &[u64], cut: &Cut, seed: &Digest) -> (Vec<u64>, Vec<Act>) {
    let (mut memory, mut acts) = (memory.to_vec(), Vec::new());
    let met = cut.letters.iter().map(Some).chain(cut.woke.then_some(None));
    for (i, l) in met.enumerate() {
        let (tag, luck) = (l.map(|l| l.words.first().copied().unwrap_or(0)), u64::from(seed[i % 50]));
        let fired = |j: usize| memory.get(j).copied().unwrap_or(0);
        let Some((j, r)) = rules.iter().enumerate().find(|(j, r)| r.tag == tag && fired(*j) < r.times && luck < r.odds) else { continue };
        if memory.len() <= j {
            memory.resize(j + 1, 0);
        }
        memory[j] += 1;
        acts.extend(r.does.iter().filter_map(|d| d.act(l)));
    }
    (memory, acts)
}

// --- The rule ---

impl Act {
    fn cost(&self) -> Option<u64> {
        match self {
            Act::Pay { lamports: n, .. } | Act::Send { lamports: n, .. } | Act::Write { fee: n, .. } | Act::Ask { lamports: n, .. } => Some(*n),
            Act::Wake { .. } | Act::Become { .. } | Act::Tool { .. } => None,
        }
    }

    /// The payment that the act is, for the act with this number.
    fn due(&self, last: u64, ask: Ask) -> Option<Due> {
        let (to, lamports, way) = match self {
            Act::Pay { to, lamports } => (to, lamports, Way::Here),
            Act::Send { to, lamports } => (to, lamports, Way::Above),
            Act::Write { to, words, fee } => (to, fee, Way::Letter(words.clone())),
            Act::Ask { request, lamports } => (request, lamports, Way::Call(ask)),
            Act::Wake { .. } | Act::Become { .. } | Act::Tool { .. } => return None,
        };
        Some(Due { to: *to, lamports: *lamports, way, last })
    }
}

/// What an episode comes to: its seed, the memory after it, and the acts that are done, with those that are not.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Outcome {
    pub seed: Digest,
    pub memory: Vec<u64>,
    pub acts: Vec<Act>,
    pub refused: Vec<Act>,
}

/// An episode that was made, for people to read: no move of an agent reads it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Episode {
    pub number: u64,
    pub letters: Vec<Letter>,
    pub woke: bool,
    pub reward: u64,
    pub outcome: Outcome,
    /// Bytes of the proof of its thought.
    pub proof: u64,
    /// Of a brain, where its acts are ([`brain::places`]).
    pub places: Vec<u64>,
}

/// The draws of blocks by their batches' slots in the ledger.
pub type Draws = BTreeMap<u64, Digest>;

/// What a receiver of an agent's moves has beside the agent (Lean `Host`).
pub trait Outside {
    fn draw(&self, slot: u64) -> Option<Digest>;
    /// Whether `shown` is what the brain with this key gives on a prompt's words.
    fn verify(&self, brain: &Digest, given: &[u64], shown: &Shown) -> Result<(), String>;
    /// What a receipt says, if it is one of a call that the agent at `me` asked for.
    fn answered(&self, me: &Key, receipt: &[u8]) -> Result<Answer, String>;
}

/// The draws and the brains that a receiver knows. It knows [`Brain::letters`] without being told.
#[derive(Clone, Debug, Default)]
pub struct Host {
    pub draws: Draws,
    pub brains: BTreeMap<Digest, Arc<Brain>>,
}

impl Host {
    pub fn brain(&self, key: &Digest) -> Option<&Arc<Brain>> {
        self.brains.get(key).or_else(|| Some(Brain::letters()).filter(|b| b.digest() == *key))
    }
}

impl Outside for Host {
    fn draw(&self, slot: u64) -> Option<Digest> {
        self.draws.get(&slot).copied()
    }

    fn verify(&self, brain: &Digest, given: &[u64], shown: &Shown) -> Result<(), String> {
        self.brain(brain).ok_or("a brain that this receiver does not know")?.verify(given, shown)
    }

    fn answered(&self, me: &Key, receipt: &[u8]) -> Result<Answer, String> {
        call::answered(me, receipt)
    }
}

fn sum(a: u64, b: u64) -> Result<u64, String> {
    a.checked_add(b).filter(|n| *n < LIMIT).ok_or_else(|| "more lamports than there are".into())
}

impl Terms {
    /// The account's key.
    pub fn digest(&self) -> Digest {
        digest50(b"solana-squared.vk.agent/v1", &[&self.to_bytes()])
    }

    /// The floor the account is under in the ledger (Lean `agentFloor`): it says what every update does.
    pub fn floor_digest(&self) -> Digest {
        digest50(b"solana-squared.agent-floor/v1", &[&self.to_bytes()])
    }

    /// Terms that receivers take. The rule is one for any; these bound its work and the leg.
    pub fn fits(&self) -> bool {
        [self.least, self.reserve, self.epoch_cap, self.bounty].iter().all(|n| *n < LIMIT)
            && [self.lapse, self.delay].iter().all(|n| *n <= HORIZON)
            && self.epoch_slots > 0
            && self.room <= MOST_ROOM
            && self.words <= MOST_WORDS
    }

    /// Whether an agent can have this mind to begin with. A reflex counts how often its rule `j` fired in word `j` of the memory, so it needs a word for each rule. A brain has
    /// places for so many letters of so many words, and somebody has to have the time to prove.
    pub fn suits(&self, mind: &Mind) -> bool {
        match mind {
            Mind::Reflex(rules) => rules.len() as u64 <= self.words,
            Mind::Vk(_) => self.room <= brain::LETTERS as u64 && self.words <= brain::WORDS as u64 && self.lapse >= LEAST_TO_PROVE,
        }
    }

    /// What of a call's payment comes back as the fee of its answer.
    fn reply(&self, lamports: u64) -> u64 {
        self.least.min(lamports)
    }

    fn admits(&self, spent: u64, n: u64, budget: u64, places: u64) -> bool {
        0 < n && dww_agent_spend(spent, n, self.epoch_cap, budget, self.reserve) == 0 && 0 < places
    }
}

impl Agent {
    /// One that nobody has paid into.
    pub fn new(mind: Mind) -> Self {
        Agent { mind, ..Agent::default() }
    }

    pub fn commitment(&self) -> Digest {
        digest50(b"solana-squared.agent/v1", &[&self.to_bytes()])
    }

    /// All that the account must hold for the agent to be what it says (Lean `Agent.held`).
    pub fn held(&self) -> u128 {
        let own = u128::from(self.treasury) + self.cut.as_ref().map_or(0, |c| u128::from(c.reward));
        own + self.inbox.iter().map(|l| u128::from(l.fee)).sum::<u128>() + self.dues.iter().map(|d| u128::from(d.lamports)).sum::<u128>()
    }

    fn used(&self, t: &Terms, slot: u64) -> u64 {
        if slot / t.epoch_slots == self.epoch { self.spent } else { 0 }
    }

    /// Whether [`Move::Cut`] would do something in `slot`.
    pub fn waits(&self, t: &Terms, slot: u64) -> bool {
        self.cut_off(t, slot).is_ok()
    }

    fn cut_off(&self, t: &Terms, slot: u64) -> Result<Agent, String> {
        if self.cut.is_some() {
            return Err("an episode is under way".into());
        }
        let (woke, spent, places) = (self.wake_at.is_some_and(|w| w <= slot), self.used(t, slot), t.room.saturating_sub(self.dues.len() as u64));
        let mut s = Agent { epoch: slot / t.epoch_slots, spent, ..self.clone() };
        if !self.inbox.is_empty() {
            let letters = std::mem::take(&mut s.inbox);
            let reward = letters.iter().try_fold(0, |n, l| sum(n, l.fee))?;
            s.cut = Some(Cut { slot, letters, woke, reward, budget: self.treasury, places });
        } else if woke && t.bounty > 0 && dww_agent_spend(spent, t.bounty, t.epoch_cap, self.treasury, t.reserve) == 0 {
            (s.treasury, s.spent) = (self.treasury - t.bounty, spent + t.bounty);
            s.cut = Some(Cut { slot, letters: vec![], woke, reward: t.bounty, budget: s.treasury, places });
        } else {
            return Err("no letter waits, and no wakeup that the agent can pay for".into());
        }
        Ok(s)
    }

    /// The seed of the episode of `cut`. It is of the cut and the draw alone.
    pub fn seed(&self, t: &Terms, me: &Key, cut: &Cut, draw: &Digest) -> Digest {
        let mut prompt = Vec::new();
        self.episode.put(&mut prompt);
        self.mind.put(&mut prompt);
        self.memory.put(&mut prompt);
        self.spent.put(&mut prompt);
        cut.put(&mut prompt);
        digest50(b"SSQ/AGENT/SEED/v1", &[me, &t.digest(), &prompt, draw])
    }

    /// What the episode of `cut` comes to with what was thought: the acts that the terms let be done are done, and no others (Lean `outcome`).
    fn outcome(&self, t: &Terms, cut: &Cut, seed: Digest, (mut memory, planned): (Vec<u64>, Vec<Act>)) -> Outcome {
        memory.truncate(t.words as usize);
        let (mut spent, mut budget, mut places) = (self.spent, cut.budget, cut.places);
        let (acts, refused) = planned.into_iter().partition(|a| match a.cost() {
            None => true,
            Some(n) if t.admits(spent, n, budget, places) => {
                (spent, budget, places) = (spent + n, budget - n, places - 1);
                true
            }
            Some(_) => false,
        });
        Outcome { seed, memory, acts, refused }
    }

    /// Whether an episode of `cut` can still be made in `slot`: one that needs a proof, for [`Terms::lapse`] slots.
    fn open(&self, t: &Terms, cut: &Cut, slot: u64) -> bool {
        matches!(self.mind, Mind::Reflex(_)) || slot <= cut.slot + t.lapse
    }

    /// The cut whose episode can be made in `slot`, and its seed.
    fn ready(&self, t: &Terms, me: &Key, slot: u64, out: &dyn Outside) -> Result<(&Cut, Digest), String> {
        let c = self.cut.as_ref().ok_or("no episode is under way")?;
        if slot < c.slot + 2 {
            return Err("the block that draws for this episode is not there yet".into());
        }
        if !self.open(t, c, slot) {
            return Err("nobody proved this episode in time".into());
        }
        let draw = out.draw(c.slot + 1).ok_or("this receiver does not know the draw after the cut")?;
        Ok((c, self.seed(t, me, c, &draw)))
    }

    /// The episode that is under way, as whoever takes `shown` has it, or why it cannot be made in `slot`.
    pub fn episode(&self, t: &Terms, me: &Key, slot: u64, out: &dyn Outside, shown: Option<&Shown>) -> Result<(&Cut, Outcome), String> {
        let (c, seed) = self.ready(t, me, slot, out)?;
        let thought = match (&self.mind, shown) {
            (Mind::Reflex(r), None) => reflex(r, &self.memory, c, &seed),
            (Mind::Vk(key), Some(x)) => {
                out.verify(key, &brain::given(self, c, &seed)?, x)?;
                brain::read(&x.words)
            }
            (Mind::Reflex(_), Some(_)) => return Err("there is nothing to show of a reflex".into()),
            (Mind::Vk(_), None) => return Err("an episode of a brain needs a proof of its thought".into()),
        };
        Ok((c, self.outcome(t, c, seed, thought)))
    }

    /// What a keeper shows for the episode that is under way: a brain's thought and its proof, which takes the brain; for a reflex, nothing.
    pub fn prove(&self, t: &Terms, me: &Key, slot: u64, host: &Host) -> Result<Option<Shown>, String> {
        let Mind::Vk(key) = &self.mind else { return Ok(None) };
        let (c, seed) = self.ready(t, me, slot, host)?;
        host.brain(key).ok_or("this keeper does not have the brain")?.prove(&brain::given(self, c, &seed)?).map(Some)
    }

    /// The agent at `me` after a move in the ledger's slot `slot`, and the lamports that its account gains (Lean `step`, `Move.gain`).
    pub fn step(&self, t: &Terms, me: &Key, slot: u64, out: &dyn Outside, m: &Move) -> Result<(Agent, i128), String> {
        self.step_told(t, me, slot, out, m).map(|(s, gain, _)| (s, gain))
    }

    /// [`Self::step`], with the episode if the move made one.
    pub fn step_told(&self, t: &Terms, me: &Key, slot: u64, out: &dyn Outside, m: &Move) -> Result<(Agent, i128, Option<Episode>), String> {
        let (mut s, mut made) = (self.clone(), None);
        let due = |place: &u64| usize::try_from(*place).ok().and_then(|i| Some((i, self.dues.get(i)?))).ok_or("no payment at this place");
        let gain = match m {
            Move::Mail(l) => {
                if l.fee < t.least || l.words.len() as u64 > t.words {
                    return Err(format!("a letter has a fee of {} lamports at least, and {} words at most", t.least, t.words));
                }
                if self.inbox.len() as u64 >= t.room {
                    return Err("no more letters fit before the next episode".into());
                }
                s.inbox.push(l.clone());
                i128::from(l.fee)
            }
            Move::Fund { lamports, .. } => {
                s.treasury = sum(self.treasury, *lamports)?;
                i128::from(*lamports)
            }
            Move::Cut => return Ok((self.cut_off(t, slot)?, 0, None)),
            Move::Crank { shown, .. } => {
                let (c, o) = self.episode(t, me, slot, out, shown.as_ref())?;
                let paid: u64 = o.acts.iter().filter_map(Act::cost).sum();
                let (mut wake, mut next) = (None, None);
                for a in &o.acts {
                    match a {
                        Act::Wake { after } => wake = Some(c.slot + after.min(&HORIZON)),
                        Act::Become { mind } => next = Some((*mind, c.slot + t.delay)),
                        _ => {}
                    }
                }
                s.dues.extend((0..).zip(&o.acts).filter_map(|(place, a)| a.due(c.slot + t.lapse, Ask { episode: self.episode, place })));
                s.wake_at = wake.or(if c.woke { None } else { self.wake_at });
                s.next = next.or(self.next);
                (s.memory, s.episode, s.cut) = (o.memory.clone(), self.episode + 1, None);
                (s.treasury, s.spent) = (self.treasury.checked_sub(paid).ok_or("more than the treasury")?, self.spent + paid);
                let (letters, proof) = (c.letters.clone(), shown.as_ref().map_or(0, |x| x.proof.len() as u64));
                let places = shown.as_ref().map_or(vec![], |x| brain::places(&x.words));
                made = Some(Episode { number: s.episode, letters, woke: c.woke, reward: c.reward, outcome: o, proof, places });
                -i128::from(c.reward)
            }
            Move::Pass => {
                let c = self.cut.as_ref().ok_or("no episode is under way")?;
                if self.open(t, c, slot) {
                    return Err("this episode can still be made".into());
                }
                s.treasury = sum(self.treasury, c.reward)?;
                (s.episode, s.cut, s.wake_at) = (self.episode + 1, None, if c.woke { None } else { self.wake_at });
                0
            }
            Move::Fulfil { keeper, receipt } => {
                let a = out.answered(me, &receipt.0)?;
                let i = self.dues.iter().position(|d| d.to == a.request && d.way == Way::Call(a.ask)).ok_or("no payment waits for the call that this is a receipt of")?;
                if a.keeper != *keeper {
                    return Err("another keeper made this call".into());
                }
                if self.inbox.len() as u64 >= t.room {
                    return Err("the answer does not fit before the next episode".into());
                }
                let d = s.dues.remove(i);
                let (fee, mut words) = (t.reply(d.lamports), a.words);
                words.truncate(usize::try_from(t.words).unwrap_or(usize::MAX));
                s.inbox.push(Letter { sender: d.to, words, fee });
                -i128::from(d.lamports - fee)
            }
            Move::Collect { place } => {
                let (i, d) = due(place)?;
                if matches!(d.way, Way::Call(_)) {
                    return Err("this payment is for whoever shows a receipt of the call".into());
                }
                s.dues.remove(i);
                -i128::from(d.lamports)
            }
            Move::Lapse { place } => {
                let (i, d) = due(place)?;
                if slot <= d.last {
                    return Err(format!("it can be collected up to slot {}", d.last));
                }
                s.dues.remove(i);
                s.treasury = sum(self.treasury, d.lamports)?;
                0
            }
            Move::Adopt(mind) => {
                let (chosen, from) = self.next.filter(|_| self.cut.is_none()).ok_or("the agent has not chosen another mind, or an episode is under way")?;
                if mind.digest() != chosen {
                    return Err("another mind than the agent chose".into());
                }
                if slot < from {
                    return Err(format!("the mind can be put in from slot {from} on"));
                }
                (s.mind, s.next) = (mind.clone(), None);
                0
            }
        };
        Ok((s, gain, made))
    }
}

// --- Legs ---

/// The transaction that a move is made in. It is of the move and all that is in it, so whoever signs a leg of the transaction signs for the move.
#[derive(Clone, Debug)]
pub struct Asks {
    pub salt: Root,
    pub exits: Vec<Crossing>,
    /// The accounts with a leg, in order.
    pub touched: Vec<Key>,
}

impl Asks {
    pub fn tx(&self) -> Root {
        tx_of(&self.salt, &self.exits, self.touched.iter().map(short))
    }
}

fn salt(me: &Key, what: &[u8], number: u64) -> Root {
    short(&digest50(b"solana-squared.agent-asks/v1", &[me, what, &number.to_le_bytes()]))
}

impl Move {
    /// The move as whoever signs for it means it. A brain's thought is left out: there is one, whoever shows it, so anybody can add it to what a keeper signed.
    fn meant(&self) -> Move {
        match self {
            Move::Crank { keeper, .. } => Move::Crank { keeper: *keeper, shown: None },
            m => m.clone(),
        }
    }

    /// The transaction in which the agent at `me`, as it is `before`, makes this move. `number` tells apart equal ones.
    pub fn asks(&self, me: &Key, before: &Agent, number: u64) -> Result<Asks, String> {
        let of = |touched: Vec<Key>| Asks { salt: salt(me, &bytes_of(&self.meant()), number), exits: vec![], touched };
        let a = match self {
            Move::Mail(l) => of(vec![l.sender, *me]),
            Move::Fund { from, .. } => of(vec![*from, *me]),
            Move::Cut | Move::Pass | Move::Lapse { .. } | Move::Adopt(_) => of(vec![*me]),
            Move::Crank { keeper, .. } | Move::Fulfil { keeper, .. } => of(vec![*me, *keeper]),
            Move::Collect { place } => {
                let d = usize::try_from(*place).ok().and_then(|i| before.dues.get(i)).ok_or("no payment at this place")?;
                match &d.way {
                    // The transaction is the letter's, so the other agent takes it as a letter or not at all.
                    Way::Letter(words) => {
                        let l = Move::Mail(Letter { sender: *me, words: words.clone(), fee: d.lamports });
                        Asks { salt: salt(&d.to, &bytes_of(&l), number), exits: vec![], touched: vec![*me, d.to] }
                    }
                    Way::Call(_) => return Err("this payment is for whoever shows a receipt of the call".into()),
                    way => {
                        let salt = salt(me, &[&bytes_of(self)[..], &bytes_of(d)].concat(), number);
                        let (exits, touched) = if *way == Way::Above { (vec![Crossing::value(short(&d.to), d.lamports)], vec![*me]) } else { (vec![], vec![*me, d.to]) };
                        Asks { salt, exits, touched }
                    }
                }
            }
        };
        if a.touched.iter().filter(|k| *k == me).count() != 1 {
            return Err("an agent has nothing to do with itself".into());
        }
        Ok(a)
    }
}

/// A leg of such an account.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AgentLeg {
    pub terms: Terms,
    pub before: Agent,
    pub action: Move,
    pub number: u64,
}
bytes!(struct AgentLeg { terms, before, action, number });
wire!(AgentLeg);

impl AgentLeg {
    /// Whether the leg `st` of an account with these terms is this move; `name` is how the ledger names a digest.
    pub fn check(&self, name: &dyn Fn(&Digest) -> Digest, out: &dyn Outside, st: &LegStatement) -> Result<(), String> {
        if name(&self.before.commitment()) != st.before {
            return Err("not the agent as it is now".into());
        }
        let (after, gain) = self.before.step(&self.terms, &st.key, st.slot, out, &self.action)?;
        if name(&after.commitment()) != st.after {
            return Err("the agent after it is another".into());
        }
        if st.deltas.iter().any(|d| d.asset != NATIVE && d.delta != 0) || st.deltas.iter().map(|d| i128::from(d.delta)).sum::<i128>() != gain {
            return Err("the leg does not move what the agent does".into());
        }
        if wide(&self.action.asks(&st.key, &self.before, self.number)?.tx()) != st.tx {
            return Err("a move of another transaction".into());
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "agent_tests.rs"]
mod tests;
