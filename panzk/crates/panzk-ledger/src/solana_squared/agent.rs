// SPDX-License-Identifier: AGPL-3.0-or-later
//! Agents that nobody has the key of, and that anybody can run (Lean `PanZk.Zkvm.SovereignAgent` and `SovereignReflex`, definition by definition).
//!
//! The account's key is its [`Terms`]. No secret goes with it, and no other key can take its place. Its commitment is of an [`Agent`]: the mind, the memory,
//! the letters that wait, the money and what is owed. A leg is one [`Move`], which every receiver makes itself.
//!
//! * [`Move::Mail`]: a letter with a fee. The sender's account pays it in the same transaction, whose digest has the letter's words ([`Move::asks`]): so the
//!   signature on the payment is the signature under the letter.
//! * [`Move::Cut`]: anybody cuts off the letters that wait, with all else that the episode reads. Nothing that anybody does later changes it.
//! * [`Move::Crank`]: from the second slot after the cut, anybody makes the episode, and has the letters' fees for it. Its seed is of the cut and of the draw of
//!   the first slot after it, which the terms' own beacon has ([`beacon`]) and whoever cranks shows. There is no other seed, so there is one outcome (Lean `episode_output_unique`) and nothing to dispute. A [`Mind::Reflex`] is run by every
//!   receiver. A [`Mind::Vk`] is a brain ([`brain`]) that the keeper runs, and receivers check its proof.
//! * [`Move::Pass`]: an episode that nobody proved in [`Terms::lapse`] slots is over, with nothing done.
//! * [`Move::Fulfil`]: money that an episode set aside for a call of a service outside is for whoever shows a receipt of it ([`call`]), and the answer is a letter.
//!   Each call has a number of its own ([`Ask`]), which the quorum binds to both directions of the proved session, so a receipt pays once and calls are answered in any order.
//! * [`Move::Collect`]: a payment that an episode decided on leaves: to an account here whose holder signs for it, to an address on L1, or with a letter to another agent.
//!   One that nobody collects goes back ([`Move::Lapse`]).
//! * [`Move::Adopt`]: the mind that an episode chose is put in, some slots after.
//! * [`Move::Improve`]: anybody puts a cheaper brain in, whose circuit takes the same public words, and is paid for it out of the agent's own money (Lean `AutonomousBountyLoop.Upgrades`).
//!   The agent's terms say what a unit of weight is worth ([`BrainAsks`]). The prize is a spending like any other: it is in the epoch's cap and leaves the reserve. It goes to an address on
//!   L1 that the certificate names. Nobody decides anything: such a brain thinks what the one before it would have thought, so it is in force at once.
//! * [`Move::FundVec`], [`Move::CollectAsset`], [`Move::LapseAsset`]: the same for the assets other than lamports that the terms name ([`AssetCap`]), each with a
//!   reserve and an epoch's cap of its own. An [`Act::PayVec`] is done in full or not at all.
//!
//! What the acts of an episode may spend is decided by the linked `spend64` of `SovereignSpend.lean`: the reserve and the epoch's cap hold whatever the mind is.
//!
//! An [`Act::Soon`] is a promise ([`SoonPortHeader`]). It is done when its constraint book is one of the keys in the terms ([`Terms::soon_vks`]): the key of a policy
//! specialized to its public words ([`residual_mosaic_vk_digest`], Lean `futamuraSoonGate`, `admits_soon_eq_gate`).
//!
//! Every digest here but the floor's and the salts' is of the step ledger's compression ([`digest`]), so a proof can open it: [`book`] is the program whose proof shows a move of an agent of lamports
//! alone with a reflex.

use std::collections::BTreeMap;
use std::sync::Arc;

use dsig_solana_wire::ledger_run::Crossing;

use super::basket_market::Store;
use super::bounty_hunter::Weights;
use super::step::claims::key_of;
use super::step::{LIMIT, Root, home_of, narrow, short, tx_of, wide};
use super::word_ratchet;
use super::{Asset, Delta, Digest, Key, LegStatement, NATIVE};
use crate::bushel_host::digest50;
use crate::residual_membrane::{MembraneExpr, ResidualCircuitVk, WordLcnfBinOp, WordLcnfShiftOp};
use crate::soonvar::{PipelineMode, SoonPortHeader};

pub mod beacon;
pub mod book;
pub mod brain;
pub mod brain_book;
pub mod call;
pub mod digest;
pub mod fulfil;
pub use beacon::{Beacon, BeaconTree, Opening, Secret};
pub use brain::{Brain, Prompt, Shown};

// Compiled from panzk/lean/PanZk/Zkvm/SovereignSpend.lean by build.rs: `spend64_iff` says that it is Lean `SpendOk`, and `admits_eq_spend64` that it is what admits an act. The other two are what an
// accepted spend leaves (`spend64_after`).
unsafe extern "C" {
    /// 0 accepts, 1 is the epoch's cap, 2 what the treasury has, 3 its reserve.
    #[doc(hidden)]
    pub safe fn dww_agent_spend(epoch_spent: u64, proposed: u64, max_epoch_spend: u64, vault_free: u64, floor_reserve: u64) -> u8;
    #[doc(hidden)]
    pub safe fn dww_agent_spent_after(epoch_spent: u64, proposed: u64) -> u64;
    #[doc(hidden)]
    pub safe fn dww_agent_free_after(vault_free: u64, proposed: u64) -> u64;
}

/// Bytes of a reflex, at most. It is in every leg.
pub const MOST_MIND: usize = 1 << 12;
/// Letters that wait and payments, at most: a seed has a byte for each and one for the wakeup.
pub const MOST_ROOM: u64 = 48;
pub const MOST_WORDS: u64 = 64;
/// Assets other than lamports that an agent's terms name, and keys of promises, at most; and the bytes of terms, at most.
pub const MOST_ASSET_CAPS: usize = 8;
pub const MOST_SOON_VKS: usize = 8;
pub const MOST_TERMS: usize = 1 << 10;
/// The least slots for an episode that needs a proof.
const LEAST_TO_PROVE: u64 = 16;
/// Wakeups, payments and changes of mind are no further off than this.
const HORIZON: u64 = 1 << 32;

/// What the agent keeps of an asset other than lamports, and what it may spend of it in an epoch (Lean `AssetCap`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AssetCap {
    pub asset: Asset,
    pub reserve: u64,
    pub epoch_cap: u64,
}

/// What an agent has of an asset other than lamports, and what it spent of it in the epoch of the last cut (Lean `AssetVault`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AssetVault {
    pub asset: Asset,
    pub treasury: u64,
    pub spent: u64,
}

/// A payment of one non-native asset. Repeated entries of that asset add up (Lean `AssetDue`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AssetDue {
    pub to: Key,
    pub deltas: Vec<(Asset, u64)>,
    /// After this slot it may go back.
    pub last: u64,
}

/// What an agent is for good.
#[derive(Clone, Debug, PartialEq, Eq)]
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
    /// The assets other than lamports that the agent spends. Of any other it spends nothing, and takes none.
    pub asset_caps: Vec<AssetCap>,
    /// The keys under which the agent promises ([`residual_mosaic_vk_digest`]).
    pub soon_vks: Vec<Digest>,
    /// What it pays for a cheaper brain, if it pays for one.
    pub asks: Option<BrainAsks>,
    /// Where the draws of its episodes come from.
    pub beacon: Beacon,
}

/// What an agent pays for a brain that takes the same public words for less (Lean `AutonomousBountyLoop.Asks`). How many of those words are the prompt's is the same for every brain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BrainAsks {
    /// Lamports for each unit of weight saved.
    pub reward: u64,
    pub weights: Weights,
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
    /// A promise, under a key that the terms have (Lean `soonEpisode`).
    Soon(SoonPortHeader),
    /// Lamports for whoever shows a receipt of the call with this digest ([`call::Call`]).
    Ask { request: Digest, lamports: u64 },
    /// Amounts of assets other than lamports, all of them or none.
    PayVec { to: Key, deltas: Vec<(Asset, u64)> },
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
    /// What was spent of each other asset in the epoch, what there is of it, and the places for payments of them.
    pub asset_spent: Vec<(Asset, u64)>,
    pub asset_budgets: Vec<(Asset, u64)>,
    pub asset_places: u64,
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
    /// A zero ID in a reflex template asks for a fresh ID at each firing.
    Soon(SoonPortHeader),
    Ask { request: Digest, lamports: Amount },
    PayVec { to: Whom, deltas: Vec<(Asset, Amount)> },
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
    /// One for each other asset that it was given, and the payments of them that wait.
    pub asset_vaults: Vec<AssetVault>,
    pub asset_dues: Vec<AssetDue>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Move {
    Mail(Letter),
    Fund { from: Key, lamports: u64 },
    Cut,
    /// `keeper` has the reward. `opening` opens the slot after the cut under the terms' beacon. `shown` is a brain's thought; of a reflex there is nothing to show.
    Crank { keeper: Key, opening: Opening, shown: Option<Shown> },
    /// Nobody proved the episode in time.
    Pass,
    /// `keeper` shows a receipt of a call ([`call::Call::with`]), and has what was set aside for it.
    Fulfil { keeper: Key, receipt: Receipt },
    Collect { place: u64 },
    Lapse { place: u64 },
    /// The next mind begins with the memory that the last one left: a reflex reads the first words as the counts of its rules.
    Adopt(Mind),
    /// Amounts of assets that the terms name, from `from`.
    FundVec { from: Key, deltas: Vec<(Asset, u64)> },
    CollectAsset { place: u64 },
    LapseAsset { place: u64 },
    /// `brain` is in force from now on, and `prize` lamports leave to `finder`'s address on L1. `certificate` is of the two brains and of `finder` ([`word_ratchet::improvement`]).
    Improve { brain: Parts, certificate: Receipt, finder: [u8; 32], prize: u64 },
}

/// A brain by its circuit and its run order ([`Brain::load`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Parts {
    pub slbc: Receipt,
    pub slrn: Receipt,
}

impl Parts {
    pub fn of(slbc: &[u8], slrn: &[u8]) -> Self {
        Parts { slbc: Receipt(slbc.to_vec()), slrn: Receipt(slrn.to_vec()) }
    }

    pub fn load(&self) -> Result<Brain, String> {
        Brain::load(self.slbc.0.clone(), self.slrn.0.clone())
    }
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

impl<const N: usize> Bytes for [u8; N] {
    fn put(&self, b: &mut Vec<u8>) {
        b.extend(self);
    }

    fn take(b: &mut &[u8]) -> Option<Self> {
        let (d, rest) = b.split_first_chunk()?;
        *b = rest;
        Some(*d)
    }
}

impl Bytes for Root {
    fn put(&self, b: &mut Vec<u8>) {
        self.iter().for_each(|w| w.put(b));
    }

    fn take(b: &mut &[u8]) -> Option<Self> {
        Some([u64::take(b)?, u64::take(b)?, u64::take(b)?, u64::take(b)?])
    }
}

impl Bytes for Opening {
    fn put(&self, b: &mut Vec<u8>) {
        self.0.put(b);
    }

    fn take(b: &mut &[u8]) -> Option<Self> {
        Vec::take(b).map(Opening)
    }
}

/// Byte encoding of a promise header (Lean `SoonPortHeader`; superseded by Lean `promiseD`).
impl Bytes for SoonPortHeader {
    fn put(&self, b: &mut Vec<u8>) {
        self.soon_id.put(b);
        self.mode.tag().put(b);
        self.constraint_book_vk.put(b);
        self.full_membrane_root.put(b);
        self.open_era.put(b);
        self.expiry_era.put(b);
        self.stapled_value_digest.put(b);
        self.lattice_bound_digest.put(b);
    }

    fn take(b: &mut &[u8]) -> Option<Self> {
        let soon_id = u64::take(b)?;
        let mode = match u64::take(b)? {
            0 => PipelineMode::Arg,
            1 => PipelineMode::CalleeTarget,
            _ => return None,
        };
        Some(SoonPortHeader {
            soon_id,
            mode,
            constraint_book_vk: Bytes::take(b)?,
            full_membrane_root: Bytes::take(b)?,
            open_era: u64::take(b)?,
            expiry_era: u64::take(b)?,
            stapled_value_digest: Bytes::take(b)?,
            lattice_bound_digest: Bytes::take(b)?,
        })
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

bytes!(struct AssetCap { asset, reserve, epoch_cap });
bytes!(struct AssetVault { asset, treasury, spent });
bytes!(struct AssetDue { to, deltas, last });
bytes!(struct Weights { mul, and, shifted, shout });
bytes!(struct BrainAsks { reward, weights });
bytes!(struct Parts { slbc, slrn });
bytes!(struct Beacon { depth, roots });
bytes!(struct Secret { secret, path });
bytes!(struct Terms { least, reserve, epoch_cap, epoch_slots, bounty, room, words, lapse, delay, asset_caps, soon_vks, asks, beacon });
bytes!(struct Letter { sender, words, fee });
bytes!(enum Way { 0 => Here, 1 => Above, 2 => Letter(words), 3 => Call(ask) });
bytes!(struct Ask { episode, place });
bytes!(enum Act {
    0 => Pay { to, lamports }, 1 => Send { to, lamports }, 2 => Write { to, words, fee }, 3 => Wake { after }, 4 => Become { mind }, 5 => Soon(promise),
    6 => Ask { request, lamports }, 7 => PayVec { to, deltas }
});
bytes!(struct Outcome { seed, memory, acts, refused });
bytes!(struct Episode { number, letters, woke, reward, outcome, proof, places });
bytes!(struct Due { to, lamports, way, last });
bytes!(struct Cut { slot, letters, woke, reward, budget, places, asset_spent, asset_budgets, asset_places });
bytes!(enum Amount { 0 => Lit(n), 1 => Word(k) });
bytes!(enum Whom { 0 => Sender, 1 => Lit(k) });
bytes!(enum Does {
    0 => Pay { to, lamports }, 1 => Send { to, lamports }, 2 => Write { to, words, fee }, 3 => Wake { after }, 4 => Become { mind }, 5 => Soon(promise),
    6 => Ask { request, lamports }, 7 => PayVec { to, deltas }
});
bytes!(struct Rule { tag, odds, times, does });
bytes!(struct Agent { mind, memory, episode, inbox, cut, treasury, epoch, spent, wake_at, dues, next, asset_vaults, asset_dues });
bytes!(enum Move {
    0 => Mail(l), 1 => Fund { from, lamports }, 2 => Cut, 3 => Crank { keeper, opening, shown }, 4 => Collect { place }, 5 => Lapse { place }, 6 => Adopt(m), 7 => Pass,
    8 => Fulfil { keeper, receipt }, 9 => FundVec { from, deltas }, 10 => CollectAsset { place }, 11 => LapseAsset { place },
    12 => Improve { brain, certificate, finder, prize }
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
wire!(Terms Mind Agent Shown Episode Opening);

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
            Does::Soon(promise) => Act::Soon(promise.clone()),
            Does::Ask { request, lamports } => Act::Ask { request: *request, lamports: lamports.of(l) },
            Does::PayVec { to, deltas } => Act::PayVec { to: to.of(l)?, deltas: deltas.iter().map(|(a, n)| (*a, n.of(l))).collect() },
        })
    }
}

/// The memory after a reflex, and the acts (Lean `Reflex.think`).
fn reflex(rules: &[Rule], memory: &[u64], cut: &Cut, seed: &Digest, episode: u64) -> Result<(Vec<u64>, Vec<Act>), String> {
    let mut issued = vec![0u64; rules.len()];
    let (mut memory, mut acts) = (memory.to_vec(), Vec::new());
    let met = cut.letters.iter().map(Some).chain(cut.woke.then_some(None));
    for (i, l) in met.enumerate() {
        let (tag, luck) = (l.map(|l| l.words.first().copied().unwrap_or(0)), digest::luck(&short(seed), i as u64));
        let fired = |j: usize| memory.get(j).copied().unwrap_or(0);
        let Some((j, r)) = rules.iter().enumerate().find(|(j, r)| r.tag == tag && fired(*j) < r.times && luck < r.odds) else { continue };
        if memory.len() <= j {
            memory.resize(j + 1, 0);
        }
        memory[j] += 1;
        for mut act in r.does.iter().filter_map(|d| d.act(l)) {
            if let Act::Soon(p) = &mut act && p.soon_id == 0 {
                // Reserve a place per rule for each occurrence, including repeated letters
                // in one cut. Explicit promise IDs and brain outputs keep their meaning.
                const PER_RULE: u64 = (MOST_ROOM + 1) * MOST_MIND as u64;
                p.soon_id = episode.checked_mul(PER_RULE)
                    .and_then(|v| v.checked_add(issued[j]))
                    .and_then(|v| v.checked_mul(MOST_WORDS))
                    .and_then(|v| v.checked_add(j as u64 + 1))
                    .ok_or("episode promise ID exhausted")?;
                issued[j] += 1;
            }
            acts.push(act);
        }
    }
    Ok((memory, acts))
}

// --- The rule ---

impl Act {
    fn cost(&self) -> Option<u64> {
        match self {
            Act::Pay { lamports: n, .. } | Act::Send { lamports: n, .. } | Act::Write { fee: n, .. } | Act::Ask { lamports: n, .. } => Some(*n),
            Act::Wake { .. } | Act::Become { .. } | Act::Soon(_) | Act::PayVec { .. } => None,
        }
    }

    /// The payment that the act is, for the act with this number.
    fn due(&self, last: u64, ask: Ask) -> Option<Due> {
        let (to, lamports, way) = match self {
            Act::Pay { to, lamports } => (to, lamports, Way::Here),
            Act::Send { to, lamports } => (to, lamports, Way::Above),
            Act::Write { to, words, fee } => (to, fee, Way::Letter(words.clone())),
            Act::Ask { request, lamports } => (request, lamports, Way::Call(ask)),
            Act::Wake { .. } | Act::Become { .. } | Act::Soon(_) | Act::PayVec { .. } => return None,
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

/// What a receiver of an agent's moves has beside the agent (Lean `Host`).
pub trait Outside {
    /// The draw of `slot` under these terms, which `opening` opens.
    fn draw(&self, t: &Terms, slot: u64, opening: &Opening) -> Result<Root, String> {
        t.beacon.draw(slot, opening)
    }
    /// What the brain with this key thought on `p`, if `shown` shows it.
    fn thought(&self, brain: &Digest, p: &Prompt<'_>, shown: &Shown) -> Result<(Vec<u64>, Vec<Act>), String> {
        self.brain(brain).ok_or("a brain that this receiver does not know")?.thought(p, shown)
    }
    /// The brain with this key, if the receiver has it.
    fn brain(&self, key: &Digest) -> Option<&Brain>;
    /// What a receipt says, if it is one of a call that the agent at `me` asked for.
    fn answered(&self, me: &Key, receipt: &[u8]) -> Result<Answer, String>;
    fn pending_answer(&self, me: &Key, receipt: &[u8], _keeper: &Key, _dues: &[Due]) -> Result<Answer, String> {
        self.answered(me, receipt)
    }
}

/// Whether some program shows what an agent under these terms with this mind does, which takes the mind's `brain` if it has one.
pub fn provable(t: &Terms, mind: &Mind, brain: Option<&Brain>) -> Result<(), String> {
    if matches!(mind, Mind::Vk(_)) { brain_book::provable(t, mind, brain) } else { book::provable(t, mind) }
}

/// The brains that a receiver knows. It knows [`Brain::letters`] without being told.
#[derive(Clone, Debug, Default)]
pub struct Host {
    /// Where proofs show the moves of agents, the name of the shape of those proofs ([`book`]). It is in the agents' keys.
    pub shape: Option<Root>,
    /// The same of agents with a brain ([`brain_book`]).
    pub brain_shape: Option<Root>,
    pub brains: BTreeMap<Digest, Arc<Brain>>,
}

impl Host {
    /// The shape of the proofs of an agent with this mind. An agent of a network of proofs keeps its kind of mind: no program shows a change.
    pub fn shape_of(&self, mind: &Mind) -> Option<Root> {
        if matches!(mind, Mind::Vk(_)) { self.brain_shape } else { self.shape }
    }

    pub fn brain(&self, key: &Digest) -> Option<&Arc<Brain>> {
        self.brains.get(key).or_else(|| Some(Brain::letters()).filter(|b| b.digest() == *key))
    }
}

impl Outside for Host {
    fn brain(&self, key: &Digest) -> Option<&Brain> {
        Host::brain(self, key).map(|b| &**b)
    }

    fn answered(&self, me: &Key, receipt: &[u8]) -> Result<Answer, String> {
        call::answered(me, receipt)
    }

    fn pending_answer(&self, me: &Key, receipt: &[u8], keeper: &Key, dues: &[Due]) -> Result<Answer, String> {
        call::answered_if(me, receipt, |ask, k, request| {
            k == keeper && dues.iter().any(|d| d.to == *request && d.way == Way::Call(*ask))
        })
    }
}

fn sum(a: u64, b: u64) -> Result<u64, String> {
    a.checked_add(b).filter(|n| *n < LIMIT).ok_or_else(|| "more lamports than there are".into())
}

// --- Other assets ---

/// The amount of `a` in a list that has each asset once (Lean `assocGet`).
fn amount_of(l: &[(Asset, u64)], a: Asset) -> u64 {
    l.iter().find(|x| x.0 == a).map_or(0, |x| x.1)
}

/// Lean `assocSet`.
fn set_amount(l: &mut Vec<(Asset, u64)>, a: Asset, n: u64) {
    match l.iter_mut().find(|x| x.0 == a) {
        Some(x) => x.1 = n,
        None => l.push((a, n)),
    }
}

/// What there is of `a` and what was spent of it (Lean `vaultGet`).
fn vault(vs: &[AssetVault], a: Asset) -> (u64, u64) {
    vs.iter().find(|v| v.asset == a).map_or((0, 0), |v| (v.treasury, v.spent))
}

/// Lean `vaultSet`.
fn set_vault(vs: &mut Vec<AssetVault>, asset: Asset, treasury: u64, spent: u64) {
    match vs.iter_mut().find(|v| v.asset == asset) {
        Some(v) => (v.treasury, v.spent) = (treasury, spent),
        None => vs.push(AssetVault { asset, treasury, spent }),
    }
}

/// Lean `fundVaults`.
fn fund_vaults(vs: &mut Vec<AssetVault>, deltas: &[(Asset, u64)]) -> Result<(), String> {
    for &(a, n) in deltas {
        let (treasury, spent) = vault(vs, a);
        set_vault(vs, a, treasury.checked_add(n).ok_or("more of an asset than a word holds")?, spent);
    }
    Ok(())
}

/// One Step amount per distinct asset, in order of first appearance. Count places
/// and form the actual payments from the same totals, including the Step amount bound.
fn asset_totals(deltas: &[(Asset, u64)]) -> Option<Vec<(Asset, u64)>> {
    let mut totals = Vec::new();
    for &(asset, n) in deltas {
        let total = amount_of(&totals, asset).checked_add(n).filter(|n| *n < LIMIT)?;
        set_amount(&mut totals, asset, total);
    }
    Some(totals)
}

/// Split one admitted act. Preserve the committed bytes of existing single-asset
/// payments, including those that name the same asset several times.
fn asset_dues_of(to: Key, deltas: &[(Asset, u64)], last: u64) -> Result<Vec<AssetDue>, String> {
    let totals = asset_totals(deltas).ok_or("an asset payment exceeds the Step amount limit")?;
    if totals.len() == 1 {
        return Ok(vec![AssetDue { to, deltas: deltas.to_vec(), last }]);
    }
    Ok(totals.into_iter().map(|delta| AssetDue { to, deltas: vec![delta], last }).collect())
}

/// What is left of an episode's means (Lean `Purse`).
struct Purse {
    spent: u64,
    budget: u64,
    places: u64,
    asset_spent: Vec<(Asset, u64)>,
    asset_budget: Vec<(Asset, u64)>,
    asset_places: u64,
}

impl Purse {
    /// Whether the act is done, and if it is, the purse after it (Lean `Purse.admits`, `Purse.after`).
    fn takes(&mut self, t: &Terms, a: &Act) -> bool {
        match a {
            Act::Soon(promise) => t.soon_vks.contains(&promise.constraint_book_vk),
            Act::PayVec { deltas, .. } => {
                if deltas.is_empty() || self.asset_places == 0 {
                    return false;
                }
                let Some((spent, budget)) = t.spends(&self.asset_spent, &self.asset_budget, deltas) else { return false };
                let Some(totals) = asset_totals(deltas) else { return false };
                let Some(left) = self.asset_places.checked_sub(totals.len() as u64) else { return false };
                (self.asset_spent, self.asset_budget, self.asset_places) = (spent, budget, left);
                true
            }
            _ => match a.cost() {
                None => true,
                Some(n) if t.admits(self.spent, n, self.budget, self.places) => {
                    (self.spent, self.budget, self.places) = (self.spent + n, self.budget - n, self.places - 1);
                    true
                }
                Some(_) => false,
            },
        }
    }
}

// --- Promises ---

/// The key of a specialized policy: `TurboSHAKE256("SSQMOSVK1" || mosaic_subcube_desc || gbf_structure_root)`, each part with its length before it (Lean `mosaicVkDigest`).
pub fn mosaic_vk_digest(mosaic_subcube_desc: &[u8], gbf_structure_root: &[u8]) -> Digest {
    digest50(b"SSQMOSVK1", &[mosaic_subcube_desc, gbf_structure_root])
}

/// Lean `encodeMembraneExprBytes`.
fn membrane_expr_bytes(e: &MembraneExpr, b: &mut Vec<u8>) {
    let put = |b: &mut Vec<u8>, n: u64| b.extend(n.to_le_bytes());
    match e {
        MembraneExpr::PubStatic(i) => [0, *i as u64].iter().for_each(|n| put(b, *n)),
        MembraneExpr::HiddenState(i) => [1, *i as u64].iter().for_each(|n| put(b, *n)),
        MembraneExpr::Hole(i) => [2, *i as u64].iter().for_each(|n| put(b, *n)),
        MembraneExpr::Const64(v) => [3, *v].iter().for_each(|n| put(b, *n)),
        MembraneExpr::BinOp(op, x, y) => {
            let tag = match op {
                WordLcnfBinOp::Add64 => 10,
                WordLcnfBinOp::Sub64 => 11,
                WordLcnfBinOp::Mul64 => 12,
                WordLcnfBinOp::And64 => 13,
                WordLcnfBinOp::Or64 => 14,
                WordLcnfBinOp::Xor64 => 15,
                WordLcnfBinOp::Ltu64 => 16,
                WordLcnfBinOp::Eq64 => 17,
            };
            put(b, tag);
            membrane_expr_bytes(x, b);
            membrane_expr_bytes(y, b);
        }
        MembraneExpr::ShiftOp(op, x, k) => {
            let tag = match op {
                WordLcnfShiftOp::Shl64 => 20,
                WordLcnfShiftOp::Lsr64 => 21,
            };
            put(b, tag);
            put(b, *k as u64);
            membrane_expr_bytes(x, b);
        }
        MembraneExpr::Gamma { cond, when_true, when_false } => {
            put(b, 30);
            membrane_expr_bytes(cond, b);
            membrane_expr_bytes(when_true, b);
            membrane_expr_bytes(when_false, b);
        }
        MembraneExpr::LutLookup { table_id, idx } => {
            put(b, 40);
            put(b, *table_id as u64);
            membrane_expr_bytes(idx, b);
        }
    }
}

/// The key of a specialized policy by its parts (Lean `residualMosaicVkDigest`): its counts are the description, and the lookup tables and then the outputs are the
/// structure. The tables are in it because the outputs read them: the same outputs over other tables are another key.
pub fn residual_mosaic_vk_digest_of(num_hidden_state: u64, num_holes: u64, gate_count: u64, lut_count: u64, tables: &[Vec<u64>], outputs: &[MembraneExpr]) -> Digest {
    let words = |l: &[u64]| l.iter().flat_map(|n| n.to_le_bytes()).collect::<Vec<u8>>();
    let mut root = words(&[tables.len() as u64]);
    for t in tables {
        root.extend(words(&[t.len() as u64]));
        root.extend(words(t));
    }
    root.extend(words(&[outputs.len() as u64]));
    outputs.iter().for_each(|e| membrane_expr_bytes(e, &mut root));
    mosaic_vk_digest(&words(&[num_hidden_state, num_holes, gate_count, lut_count]), &root)
}

pub fn residual_mosaic_vk_digest(vk: &ResidualCircuitVk) -> Digest {
    residual_mosaic_vk_digest_of(vk.num_hidden_state as u64, vk.num_holes as u64, vk.gate_count as u64, vk.lut_count as u64, &vk.tables, &vk.residual_outputs)
}

/// Whether a promise is under one of these specialized policies (Lean `futamuraSoonGate`). An agent whose [`Terms::soon_vks`] are their keys makes exactly the promises
/// that this takes (Lean `admits_soon_eq_gate`).
pub fn futamura_soon_gate(vks: &[ResidualCircuitVk], promise: &SoonPortHeader) -> bool {
    vks.iter().any(|vk| residual_mosaic_vk_digest(vk) == promise.constraint_book_vk)
}

impl Terms {
    /// The floor the account is under in the ledger (Lean `agentFloor`): it says what every update does.
    pub fn floor_digest(&self) -> Digest {
        digest50(b"solana-squared.agent-floor/v1", &[&self.to_bytes()])
    }

    /// Terms that receivers take. The rule is one for any; these bound its work and the leg.
    pub fn fits(&self) -> bool {
        [self.least, self.reserve, self.epoch_cap, self.bounty].iter().all(|n| *n < LIMIT)
            && [self.lapse, self.delay].iter().all(|n| *n <= HORIZON)
            && self.lapse >= LEAST_TO_PROVE
            && self.beacon.fits()
            && self.epoch_slots > 0
            && self.room <= MOST_ROOM
            && self.words <= MOST_WORDS
            && self.asset_caps.len() <= MOST_ASSET_CAPS
            && self.asset_caps.iter().all(|c| c.asset != NATIVE)
            && self.soon_vks.len() <= MOST_SOON_VKS
            && self.asks.is_none_or(|a| a.reward < LIMIT && a.weights.mul | a.weights.and | a.weights.shifted | a.weights.shout != 0)
    }

    /// The cap of an epoch and the reserve of an asset. Of one that the terms do not name, nothing is spent (Lean `Terms.boundsAt`).
    fn bounds_at(&self, a: Asset) -> (u64, u64) {
        if a == NATIVE { (self.epoch_cap, self.reserve) } else { self.asset_caps.iter().find(|c| c.asset == a).map_or((0, 0), |c| (c.epoch_cap, c.reserve)) }
    }

    /// What is spent and what is left after all of `deltas`, if each is within its asset's cap and leaves its reserve after those before it (Lean `trySpendAssetDeltas`).
    fn spends(&self, spent: &[(Asset, u64)], budget: &[(Asset, u64)], deltas: &[(Asset, u64)]) -> Option<(Vec<(Asset, u64)>, Vec<(Asset, u64)>)> {
        let (mut spent, mut budget) = (spent.to_vec(), budget.to_vec());
        for &(a, n) in deltas {
            let ((cap, reserve), s, b) = (self.bounds_at(a), amount_of(&spent, a), amount_of(&budget, a));
            if a == NATIVE || n == 0 || dww_agent_spend(s, n, cap, b, reserve) != 0 {
                return None;
            }
            set_amount(&mut spent, a, s + n);
            set_amount(&mut budget, a, b - n);
        }
        Some((spent, budget))
    }

    /// Whether an agent can have this mind to begin with. A reflex counts how often its rule `j` fired in word `j` of the memory, so it needs a word for each rule. A brain has
    /// places for so many letters of so many words, and somebody has to have the time to prove.
    pub fn suits(&self, mind: &Mind) -> bool {
        match mind {
            Mind::Reflex(rules) => rules.len() as u64 <= self.words,
            Mind::Vk(_) => self.room <= brain::LETTERS as u64 && self.words <= brain::WORDS as u64,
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
    /// One that nobody has paid into. A reflex has a count for each of its rules.
    pub fn new(mind: Mind) -> Self {
        let memory = if let Mind::Reflex(rules) = &mind { vec![0; rules.len()] } else { vec![] };
        Agent { mind, memory, ..Agent::default() }
    }

    /// What the account must hold of an asset other than lamports: what the agent has of it, and what waits to be collected.
    pub fn held_of(&self, asset: Asset) -> u128 {
        let owed = self.asset_dues.iter().flat_map(|d| &d.deltas).filter(|d| d.0 == asset).map(|d| u128::from(d.1)).sum::<u128>();
        u128::from(vault(&self.asset_vaults, asset).0) + owed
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
        if !t.beacon.takes_cut(slot) {
            return Err("this agent's beacon has no draws left after its last slot".into());
        }
        let (woke, spent, places) = (self.wake_at.is_some_and(|w| w <= slot), self.used(t, slot), t.room.saturating_sub(self.dues.len() as u64));
        let asset_places = t.room.saturating_sub(self.asset_dues.len() as u64);
        // What was spent of an asset is counted from the beginning of the epoch (Lean `resetVaultEpoch`).
        let mut asset_vaults = self.asset_vaults.clone();
        if slot / t.epoch_slots != self.epoch {
            asset_vaults.iter_mut().for_each(|v| v.spent = 0);
        }
        let (asset_spent, asset_budgets) = (asset_vaults.iter().map(|v| (v.asset, v.spent)).collect(), asset_vaults.iter().map(|v| (v.asset, v.treasury)).collect());
        let mut s = Agent { epoch: slot / t.epoch_slots, spent, asset_vaults, ..self.clone() };
        let (letters, reward) = if !self.inbox.is_empty() {
            let letters = std::mem::take(&mut s.inbox);
            let reward = letters.iter().try_fold(0, |n, l| sum(n, l.fee))?;
            (letters, reward)
        } else if woke && t.bounty > 0 && dww_agent_spend(spent, t.bounty, t.epoch_cap, self.treasury, t.reserve) == 0 {
            (s.treasury, s.spent) = (self.treasury - t.bounty, spent + t.bounty);
            (vec![], t.bounty)
        } else {
            return Err("no letter waits, and no wakeup that the agent can pay for".into());
        };
        s.cut = Some(Cut { slot, letters, woke, reward, budget: s.treasury, places, asset_spent, asset_budgets, asset_places });
        Ok(s)
    }

    /// What an improvement in `slot` can be paid: what the epoch's cap leaves, and what is over the reserve (Lean `spare`).
    pub fn spare(&self, t: &Terms, slot: u64) -> u64 {
        t.epoch_cap.saturating_sub(self.used(t, slot)).min(self.treasury.saturating_sub(t.reserve))
    }

    /// What `parts` earns whoever `certificate` names, if it is a brain like the one in force for less weight (Lean `Claim.Holds`, `fee`).
    pub fn prize(&self, t: &Terms, slot: u64, out: &dyn Outside, parts: &Parts, certificate: &[u8], finder: &[u8; 32]) -> Result<u64, String> {
        let asks = t.asks.ok_or("this agent pays for no cheaper brain")?;
        let Mind::Vk(key) = &self.mind else { return Err("the agent's mind is no brain".into()) };
        let old = out.brain(key).filter(|b| b.hiding().is_none()).ok_or("a brain that this receiver does not know, or that no certificate is about")?;
        let [was, is] = word_ratchet::improvement(old.parts(), (&parts.slbc.0, &parts.slrn.0), certificate, finder, &asks.weights, brain::GIVEN)?;
        Ok(u64::try_from((was - is).saturating_mul(asks.reward.into())).unwrap_or(u64::MAX).min(self.spare(t, slot)))
    }

    /// The seed of the episode of `cut`. It is of the cut and the draw alone.
    pub fn seed(&self, t: &Terms, me: &Key, cut: &Cut, draw: &Root) -> Digest {
        wide(&self.seed_of(t, me, cut, draw))
    }

    /// What the episode of `cut` comes to with what was thought: the acts that the terms let be done are done, and no others (Lean `outcome`).
    fn outcome(&self, t: &Terms, cut: &Cut, seed: Digest, (mut memory, planned): (Vec<u64>, Vec<Act>)) -> Outcome {
        memory.truncate(t.words as usize);
        let (asset_spent, asset_budget) = (cut.asset_spent.clone(), cut.asset_budgets.clone());
        let mut purse = Purse { spent: self.spent, budget: cut.budget, places: cut.places, asset_spent, asset_budget, asset_places: cut.asset_places };
        let (acts, refused) = planned.into_iter().partition(|a| purse.takes(t, a));
        Outcome { seed, memory, acts, refused }
    }

    /// Whether an episode of `cut` can still be made in `slot`: for [`Terms::lapse`] slots, whatever the mind is. A secret of the beacon may never be given out, and a brain may have nobody who runs it.
    fn open(&self, t: &Terms, cut: &Cut, slot: u64) -> bool {
        slot <= cut.slot + t.lapse
    }

    /// The slot whose draw the episode under way waits for.
    pub fn awaits(&self) -> Option<u64> {
        self.cut.as_ref().map(|c| c.slot + 1)
    }

    /// The episode that can be made in `slot`.
    fn ready<'a>(&'a self, t: &Terms, me: &'a Key, slot: u64, opening: &Opening, out: &dyn Outside) -> Result<Prompt<'a>, String> {
        let c = self.cut.as_ref().ok_or("no episode is under way")?;
        if slot < c.slot + 2 {
            return Err("the slot that draws for this episode is not over yet".into());
        }
        if !self.open(t, c, slot) {
            return Err("nobody made this episode in time".into());
        }
        let draw = out.draw(t, c.slot + 1, opening)?;
        Ok(Prompt { me, agent: self, cut: c, draw, seed: self.seed(t, me, c, &draw) })
    }

    /// The episode that is under way, as whoever takes `shown` has it, or why it cannot be made in `slot`.
    pub fn episode(&self, t: &Terms, me: &Key, slot: u64, opening: &Opening, out: &dyn Outside, shown: Option<&Shown>) -> Result<(&Cut, Outcome), String> {
        let p = self.ready(t, me, slot, opening, out)?;
        let (c, seed) = (self.cut.as_ref().ok_or("no episode is under way")?, p.seed);
        let thought = match (&self.mind, shown) {
            (Mind::Reflex(r), None) => reflex(r, &self.memory, c, &seed, self.episode)?,
            (Mind::Vk(key), Some(x)) => out.thought(key, &p, x)?,
            (Mind::Reflex(_), Some(_)) => return Err("there is nothing to show of a reflex".into()),
            (Mind::Vk(_), None) => return Err("an episode of a brain needs a proof of its thought".into()),
        };
        Ok((c, self.outcome(t, c, seed, thought)))
    }

    /// What a keeper shows for the episode that is under way: a brain's thought and its proof, which takes the brain; for a reflex, nothing.
    pub fn prove(&self, t: &Terms, me: &Key, slot: u64, opening: &Opening, host: &Host) -> Result<Option<Shown>, String> {
        let Mind::Vk(key) = &self.mind else { return Ok(None) };
        let p = self.ready(t, me, slot, opening, host)?;
        host.brain(key).ok_or("this keeper does not have the brain")?.prove_episode(&p).map(Some)
    }

    /// The agent at `me` after a move in the ledger's slot `slot`, and the lamports that its account gains (Lean `step`, `Move.gain`).
    pub fn step(&self, t: &Terms, me: &Key, slot: u64, out: &dyn Outside, m: &Move) -> Result<(Agent, i128), String> {
        self.step_told(t, me, slot, out, m).map(|(s, gain, _)| (s, gain))
    }

    /// [`Self::step`], with the episode if the move made one.
    pub fn step_told(&self, t: &Terms, me: &Key, slot: u64, out: &dyn Outside, m: &Move) -> Result<(Agent, i128, Option<Episode>), String> {
        let (mut s, mut made) = (self.clone(), None);
        let due = |place: &u64| usize::try_from(*place).ok().and_then(|i| Some((i, self.dues.get(i)?))).ok_or("no payment at this place");
        let asset_due = |place: &u64| usize::try_from(*place).ok().and_then(|i| Some((i, self.asset_dues.get(i)?))).ok_or("no payment at this place");
        let gain = match m {
            Move::Mail(l) => {
                if !t.beacon.takes_cut(slot) {
                    return Err("this agent's beacon has no draws left: no more letters are taken".into());
                }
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
            Move::Crank { opening, shown, .. } => {
                let (c, o) = self.episode(t, me, slot, opening, out, shown.as_ref())?;
                let paid: u64 = o.acts.iter().filter_map(Act::cost).sum();
                let (mut wake, mut next) = (None, None);
                for a in &o.acts {
                    match a {
                        Act::Wake { after } => wake = Some(c.slot + after.min(&HORIZON)),
                        Act::Become { mind } => next = Some((*mind, c.slot + t.delay)),
                        // Lean `debitVaults`, `assetDuesOf`.
                        Act::PayVec { to, deltas } => {
                            for &(asset, n) in deltas {
                                let (treasury, spent) = vault(&s.asset_vaults, asset);
                                let (treasury, spent) = (treasury.checked_sub(n).ok_or("more than the agent has of an asset")?, spent.checked_add(n).ok_or("more of an asset than a word holds")?);
                                set_vault(&mut s.asset_vaults, asset, treasury, spent);
                            }
                            s.asset_dues.extend(asset_dues_of(*to, deltas, c.slot + t.lapse)?);
                        }
                        _ => {}
                    }
                }
                s.dues.extend((0..).zip(&o.acts).filter_map(|(place, a)| a.due(c.slot + t.lapse, Ask { episode: self.episode, place })));
                s.wake_at = wake.or(if c.woke { None } else { self.wake_at });
                s.next = next.or(self.next);
                (s.memory, s.episode, s.cut) = (o.memory.clone(), self.episode + 1, None);
                (s.treasury, s.spent) = (self.treasury.checked_sub(paid).ok_or("more than the treasury")?, self.spent + paid);
                let (letters, proof) = (c.letters.clone(), shown.as_ref().map_or(0, |x| x.proof.len() as u64));
                let places = match (&self.mind, shown) {
                    (Mind::Vk(key), Some(x)) => out.brain(key).map_or_else(|| brain::places(&x.words), |b| b.places(&x.words)),
                    _ => vec![],
                };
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
                // The node reads the entire leg under a 1 MiB bound. Leave
                // room for the number and an optional receiving account.
                if receipt.0.len() > 1 << 20 ||
                    bytes_of(t).len() + bytes_of(self).len() + bytes_of(m).len() + 8 + 50 > 1 << 20 {
                    return Err("notarized call does not fit this agent's leg".into());
                }
                let a = out.pending_answer(me, &receipt.0, keeper, &self.dues)?;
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
                if !t.suits(mind) {
                    return Err("the chosen mind does not fit these terms".into());
                }
                (s.mind, s.next) = (mind.clone(), None);
                0
            }
            Move::FundVec { deltas, .. } => {
                if deltas.is_empty() || deltas.iter().any(|(a, n)| *a == NATIVE || *n == 0 || !t.asset_caps.iter().any(|c| c.asset == *a)) {
                    return Err("an agent is given some of an asset that its terms name".into());
                }
                fund_vaults(&mut s.asset_vaults, deltas)?;
                0
            }
            Move::CollectAsset { place } => {
                s.asset_dues.remove(asset_due(place)?.0);
                0
            }
            Move::LapseAsset { place } => {
                let (i, d) = asset_due(place)?;
                if slot <= d.last {
                    return Err(format!("it can be collected up to slot {}", d.last));
                }
                s.asset_dues.remove(i);
                fund_vaults(&mut s.asset_vaults, &d.deltas)?;
                0
            }
            Move::Improve { brain, certificate, finder, prize } => {
                // The seed of an episode under way is of the mind that it was cut for.
                if self.cut.is_some() {
                    return Err("an episode is under way".into());
                }
                let due = self.prize(t, slot, out, brain, &certificate.0, finder)?;
                if *prize != due {
                    return Err(format!("this improvement earns {due} lamports now"));
                }
                if due > 0 && dww_agent_spend(self.used(t, slot), due, t.epoch_cap, self.treasury, t.reserve) != 0 {
                    return Err("more than the agent may spend".into());
                }
                if slot / t.epoch_slots != self.epoch {
                    s.asset_vaults.iter_mut().for_each(|v| v.spent = 0);
                }
                (s.epoch, s.spent, s.treasury) = (slot / t.epoch_slots, self.used(t, slot) + due, self.treasury - due);
                s.mind = Mind::Vk(brain.load()?.digest());
                -i128::from(due)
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

/// The salt of the transaction of the letter `l` to the agent at `to` (Lean `mailSalt`). A proof makes it again, so whoever signs the transaction signs for the letter's words.
fn mail_salt(to: &Key, l: &Letter, number: u64) -> Root {
    super::step::chain(&[digest::tag(8, number, 0), digest::low(to), l.dg()])
}

impl Move {
    /// The move as whoever signs for it means it. The draw and a brain's thought are left out: there is one of each, whoever shows it, so anybody can add them to what a keeper signed.
    fn meant(&self) -> Move {
        match self {
            Move::Crank { keeper, .. } => Move::Crank { keeper: *keeper, opening: Opening::default(), shown: None },
            m => m.clone(),
        }
    }

    /// What the account gains of the assets other than lamports, when the agent as it is `before` makes this move (Lean `Move.gainAt`). Entries of one asset add up.
    pub fn gains(&self, before: &Agent) -> Vec<(Asset, i128)> {
        let of = |deltas: &[(Asset, u64)], sign: i128| deltas.iter().map(|(a, n)| (*a, sign * i128::from(*n))).collect();
        match self {
            Move::FundVec { deltas, .. } => of(deltas, 1),
            Move::CollectAsset { place } => usize::try_from(*place).ok().and_then(|i| before.asset_dues.get(i)).map_or(vec![], |d| of(&d.deltas, -1)),
            _ => vec![],
        }
    }

    /// The transaction in which the agent at `me`, as it is `before`, makes this move. `number` tells apart equal ones.
    pub fn asks(&self, me: &Key, before: &Agent, number: u64) -> Result<Asks, String> {
        let of = |touched: Vec<Key>| Asks { salt: salt(me, &bytes_of(&self.meant()), number), exits: vec![], touched };
        let a = match self {
            Move::Mail(l) => Asks { salt: mail_salt(me, l, number), exits: vec![], touched: vec![l.sender, *me] },
            Move::Fund { from, .. } | Move::FundVec { from, .. } => of(vec![*from, *me]),
            Move::Cut | Move::Pass | Move::Lapse { .. } | Move::LapseAsset { .. } | Move::Adopt(_) => of(vec![*me]),
            Move::Improve { finder, prize, .. } => {
                let exits = if *prize > 0 { vec![Crossing::value(key_of(finder), *prize)] } else { vec![] };
                Asks { exits, ..of(vec![*me]) }
            }
            Move::CollectAsset { place } => {
                let d = usize::try_from(*place).ok().and_then(|i| before.asset_dues.get(i)).ok_or("no payment at this place")?;
                Asks { salt: salt(me, &[&bytes_of(self)[..], &bytes_of(d)].concat(), number), exits: vec![], touched: vec![*me, d.to] }
            }
            Move::Crank { keeper, .. } | Move::Fulfil { keeper, .. } => of(vec![*me, *keeper]),
            Move::Collect { place } => {
                let d = usize::try_from(*place).ok().and_then(|i| before.dues.get(i)).ok_or("no payment at this place")?;
                match &d.way {
                    // The transaction is the letter's, so the other agent takes it as a letter or not at all.
                    Way::Letter(words) => {
                        let l = Letter { sender: *me, words: words.clone(), fee: d.lamports };
                        Asks { salt: mail_salt(&d.to, &l, number), exits: vec![], touched: vec![*me, d.to] }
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

/// The agent account holds its first token. Each further token has one Step
/// store, using the same transaction-wide balance check as basket markets.
pub fn store_key(store: &Store) -> Root {
    home_of(&short(&store.digest()), None, &[0; 4], 0)
}

impl Move {
    /// A Step transaction can fund or collect exactly one token at a time.
    /// The primary vault is permanent, even when its balance falls to zero.
    pub fn step_store(&self, me: &Key, before: &Agent) -> Result<Option<(Store, Delta)>, String> {
        let gains = self.gains(before);
        let Some(&(asset, _)) = gains.first() else { return Ok(None) };
        if gains.iter().any(|(a, _)| *a != asset) {
            return Err("a Step leg moves one non-native asset".into());
        }
        if before.asset_vaults.first().is_none_or(|v| v.asset == asset) {
            return Ok(None);
        }
        let amount = gains.iter().map(|d| d.1).sum::<i128>();
        let delta = i64::try_from(amount).ok().filter(|d| d.unsigned_abs() < LIMIT).ok_or("an amount")?;
        Ok(Some((Store { market: *me, asset }, Delta { asset, delta })))
    }

    /// The beneficiary always has a leg. To receive another token in a different
    /// account, the beneficiary signs a zero-movement leg naming that account
    /// in the same transaction, and the receiving account signs for the credit.
    pub fn step_asks(&self, me: &Key, before: &Agent, number: u64, receiver: Option<Key>) -> Result<Asks, String> {
        let mut asks = self.asks(me, before, number)?;
        if let Some((store, _)) = self.step_store(me, before)? {
            asks.touched.push(wide(&store_key(&store)));
        }
        if let Some(key) = receiver {
            if !matches!(self, Move::CollectAsset { .. }) || narrow(&key).is_none() || asks.touched.iter().any(|k| short(k) == short(&key)) {
                return Err("a separate receiving account is only for token collection".into());
            }
            asks.touched.push(key);
        }
        Ok(asks)
    }
}

/// A leg of such an account.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AgentLeg {
    pub terms: Terms,
    pub before: Agent,
    pub action: Move,
    pub number: u64,
    /// Additional receiving account authorized by the beneficiary in this transaction.
    pub receiver: Option<Key>,
}

// Keep the original encoding for legs that need no separate receiving account.
impl Bytes for AgentLeg {
    fn put(&self, b: &mut Vec<u8>) {
        self.terms.put(b);
        self.before.put(b);
        self.action.put(b);
        self.number.put(b);
        if let Some(receiver) = self.receiver {
            receiver.put(b);
        }
    }

    fn take(b: &mut &[u8]) -> Option<Self> {
        Some(Self {
            terms: Bytes::take(b)?, before: Bytes::take(b)?, action: Bytes::take(b)?, number: Bytes::take(b)?,
            receiver: if b.is_empty() { None } else { Some(Bytes::take(b)?) },
        })
    }
}
wire!(AgentLeg);

impl AgentLeg {
    /// Whether the leg `st` of an account with these terms is this move; `name` is how the ledger names a digest.
    pub fn check(&self, name: &dyn Fn(&Digest) -> Digest, out: &dyn Outside, st: &LegStatement) -> Result<(), String> {
        if self.receiver.is_some() {
            return Err("a receiving account requires a Step transaction".into());
        }
        self.check_move(name, out, st, &self.action.asks(&st.key, &self.before, self.number)?, &[])
    }

    /// Check the logical movement across the agent and its store. The caller
    /// must settle the returned delta against the store leg in this transaction.
    pub(super) fn check_step(&self, name: &dyn Fn(&Digest) -> Digest, out: &dyn Outside, st: &LegStatement) -> Result<Vec<Delta>, String> {
        let asks = self.action.step_asks(&st.key, &self.before, self.number, self.receiver)?;
        let rest: Vec<_> = self.action.step_store(&st.key, &self.before)?.into_iter().map(|(_, d)| d).collect();
        self.check_move(name, out, st, &asks, &rest)?;
        Ok(rest)
    }

    fn check_move(&self, name: &dyn Fn(&Digest) -> Digest, out: &dyn Outside, st: &LegStatement, asks: &Asks, rest: &[Delta]) -> Result<(), String> {
        // A floor claim names the terms. Check the mind in the actual committed state too.
        if !self.terms.fits() || !self.terms.suits(&self.before.mind) {
            return Err("the agent's mind does not fit these terms".into());
        }
        if name(&self.before.commitment()) != st.before {
            return Err("not the agent as it is now".into());
        }
        let (after, gain) = self.before.step(&self.terms, &st.key, st.slot, out, &self.action)?;
        if name(&after.commitment()) != st.after {
            return Err("the agent after it is another".into());
        }
        // Of every asset the leg moves what the move does (Lean `agentFloor`).
        let (mut moved, mut gains) = (BTreeMap::<Asset, i128>::new(), BTreeMap::from([(NATIVE, gain)]));
        st.deltas.iter().chain(rest).for_each(|d| *moved.entry(d.asset).or_default() += i128::from(d.delta));
        self.action.gains(&self.before).into_iter().for_each(|(a, n)| *gains.entry(a).or_default() += n);
        moved.retain(|_, n| *n != 0);
        gains.retain(|_, n| *n != 0);
        if moved != gains {
            return Err("the leg does not move what the agent does".into());
        }
        if wide(&asks.tx()) != st.tx {
            return Err("a move of another transaction".into());
        }
        Ok(())
    }
}

#[cfg(test)]
#[path = "agent_tests.rs"]
mod tests;
