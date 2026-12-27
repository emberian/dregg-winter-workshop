// SPDX-License-Identifier: AGPL-3.0-or-later
//! The chains beside its own ledger that a network follows, for the markets whose rules read them ([`market_evidence::Seen`](panzk_zkvm::solana_squared::market_evidence::Seen)).
//!
//! Every node comes to the same number for a market, so what a node has of another chain is part of the ledger's state ([`Followed`]). It comes there by actions of batches alone ([`Anchor`]),
//! each checked by every node alike, and nothing that a node reads of an RPC of its own is in it. Whoever has the state of the other chain then shows it for a market
//! ([`Followed::shows`]), and the market is settled by that as it is by the ledger's own states: nobody signs a number.
//!
//! **What is final here follows from what the network's configuration names** ([`ChainsConfig`]).
//!
//! * Of Ethereum it names the committee that signs in one period ([`LightConfig`]). A step that two thirds of the committee signed makes a block final and names the next committee, so the
//!   network follows the chain from then on ([`chain_heads`]).
//! * Of a rollup that settles to a chain it follows, it names the chain id. The block that the rollup's contract holds for final is opened in a state of that chain's.
//! * Of Ethereum it can name checkpoints too, or in the place of a committee. A checkpoint is the hash of a block. Anybody compares it with the chain, and every block before it follows from it: a header is taken where its hash is the checkpoint, or the
//!   parent that a header already taken names, and its number is the one before ([`Blocks::follow_to`], Lean `Solana.MarketAccount.EvmAncestry`).
//! * Of Solana a checkpoint is a slot and the digest of its anchor ([`LightClientSlotAnchor`]: the commitment of the table of the accounts that the slot wrote). It is the configuration's word
//!   for that one slot, and nothing joins it to the slot before but that both are named. A slot has an anchor when it is over, so a market reads Solana in slots that were past when the network
//!   was made, and one on any other slots is not opened ([`Pins::admits`]): nobody could show them.
//!
//! A network keeps up to [`MOST_BLOCKS`] blocks per chain, dropping the lowest heights unused by open markets first.
//!
//! **No slot receipt of Solana is checked here.** So of Solana a network follows the slots that its configuration lists, and none that came after. A receipt that `WarmChainReceiver` takes would
//! be one more way for [`Followed::take`] to have a slot. It has about four megabytes, and the receiver is in no node's build.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};
use panzk_zkvm::solana_slot::account_proof::LightClientSlotAnchor;
use panzk_zkvm::solana_squared::l2_rollup_finality::{self, Rollup};
use panzk_zkvm::solana_squared::market_evidence::{BlockAnchor, Blocks, Known, Seen, Shown, Slots};
use panzk_zkvm::solana_squared::market_rule::{Feed, Path, Rule};
use panzk_zkvm::solana_squared::step::Root;
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

use crate::book::dec;
use crate::chain_heads::{self, Light, LightConfig, NoStep, RollupProof, Step, Trust};
use crate::cohort_feeds::Chain;
use crate::config::decode_hex_exact;
use crate::wire::{BinReader, BinWriter};

/// Headers that one action brings, and the bytes of one (Lean `decodeEvmHeader`).
pub const MOST_HEADERS: usize = 256;
pub const MOST_HEADER: usize = 4096;
/// Blocks and slots of a chain that a network keeps.
pub const MOST_BLOCKS: usize = 1 << 12;
pub const MOST_SLOTS: usize = 1 << 10;
/// The bytes of a slot's anchor, and of what is shown for a market.
pub const MOST_ANCHOR: usize = 1 << 16;
pub const MOST_SHOWN: usize = 4 << 20;
/// What a network keeps in all, in bytes.
const MOST: usize = 256 << 20;

// --- What a network takes for final ---

/// What is final of Ethereum's chain `chain_id`: checkpoints, which are hashes of blocks, and what its sync committees sign from `light` on.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct EthereumConfig {
    pub chain_id: u64,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub final_blocks_hex: Vec<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub light: Option<LightConfig>,
}

/// A slot of Solana, and the Keccak-256 digest of the bytes of its anchor.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SlotConfig {
    pub slot: u64,
    pub anchor_hex: String,
}

/// The checkpoints of the chain of Solana whose genesis has the hash `genesis_hex`: slots in a row.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct SolanaConfig {
    pub genesis_hex: String,
    pub slot_anchors: Vec<SlotConfig>,
}

impl SolanaConfig {
    /// Every slot of `slots`.
    pub fn of(genesis: &[u8; 32], slots: &Slots) -> Self {
        let one = |a: &LightClientSlotAnchor| SlotConfig { slot: a.slot, anchor_hex: hex::encode(anchor_digest(&a.to_bytes())) };
        SolanaConfig { genesis_hex: hex::encode(genesis), slot_anchors: slots.iter().map(one).collect() }
    }
}

/// The chains that a network follows, and what it takes for final of each.
#[derive(Clone, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
pub struct ChainsConfig {
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub ethereum: Vec<EthereumConfig>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub solana: Vec<SolanaConfig>,
    /// The chain ids of rollups that settle to one of `ethereum`: 8453 is Base, and 4663 is Robinhood Chain. This program has their contracts ([`chain_heads::rollup`]).
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub rollups: Vec<u64>,
}

impl ChainsConfig {
    pub fn is_empty(&self) -> bool {
        self.ethereum.is_empty() && self.solana.is_empty() && self.rollups.is_empty()
    }
}

/// The digest that a configuration names a slot's anchor by.
pub fn anchor_digest(anchor: &[u8]) -> [u8; 32] {
    HostKeccak256.keccak256(anchor)
}

/// The same, read.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Pins {
    /// The local price feed opens the pool directly on fixed-liquidity accounts.
    pub(crate) fixed_clmm: bool,
    ethereum: BTreeMap<u64, BTreeSet<[u8; 32]>>,
    solana: BTreeMap<[u8; 32], BTreeMap<u64, [u8; 32]>>,
    light: BTreeMap<u64, Trust>,
    rollups: BTreeMap<u64, &'static Rollup>,
}

impl Pins {
    pub fn of(c: &ChainsConfig) -> Result<Self, String> {
        let all = |what: &str, l: &[String]| l.iter().map(|h| decode_hex_exact::<32>(what, h)).collect::<Result<BTreeSet<_>, _>>();
        let mut pins = Pins::default();
        for e in &c.ethereum {
            pins.ethereum.entry(e.chain_id).or_default().extend(all("final_blocks_hex", &e.final_blocks_hex)?);
            if let Some(l) = &e.light {
                pins.light.insert(e.chain_id, Trust::of(l)?);
            }
        }
        for s in &c.solana {
            let genesis = decode_hex_exact("genesis_hex", &s.genesis_hex)?;
            let pinned = pins.solana.entry(genesis).or_default();
            for a in &s.slot_anchors {
                let named = decode_hex_exact("anchor_hex", &a.anchor_hex)?;
                if pinned.insert(a.slot, named).is_some_and(|had| had != named) {
                    return Err(format!("Solana {}: two anchors of slot {}", s.genesis_hex, a.slot));
                }
            }
            if pinned.len() > MOST_SLOTS {
                return Err(format!("Solana {} has the anchors of {} slots, at most {MOST_SLOTS} fit", s.genesis_hex, pinned.len()));
            }
            // A slot is taken after the one before it, so nothing past a gap ever would be.
            if let (Some((first, _)), Some((last, _))) = (pinned.first_key_value(), pinned.last_key_value()) && last - first != pinned.len() as u64 - 1 {
                return Err(format!("Solana {}: anchors of slots {first} to {last} with one left out", s.genesis_hex));
            }
        }
        for id in &c.rollups {
            let r = chain_heads::rollup(*id).ok_or_else(|| format!("rollups: this program does not know the contracts of chain {id}"))?;
            if !pins.follows(&Chain::Ethereum(r.parent)) {
                return Err(format!("rollups: chain {id} settles to chain {}, which the configuration does not follow", r.parent));
            }
            pins.rollups.insert(*id, r);
        }
        Ok(pins)
    }

    /// Whose signatures make blocks of Ethereum's chain `id` final.
    pub fn light(&self, id: u64) -> Option<&Trust> {
        self.light.get(&id)
    }

    pub fn rollup(&self, id: u64) -> Option<&'static Rollup> {
        self.rollups.get(&id).copied()
    }

    /// The checkpoints of Ethereum's chain `id`.
    pub fn blocks(&self, id: u64) -> impl Iterator<Item = &[u8; 32]> {
        self.ethereum.get(&id).into_iter().flatten()
    }

    /// The digests of the slots of Solana that the configuration names.
    pub fn slots(&self, genesis: &[u8; 32]) -> impl Iterator<Item = &[u8; 32]> {
        self.solana.get(genesis).into_iter().flat_map(BTreeMap::values)
    }

    /// Whether the configuration says what is final of the chain.
    pub fn follows(&self, c: &Chain) -> bool {
        match c {
            Chain::Ethereum(id) => self.ethereum.get(id).is_some_and(|p| !p.is_empty()) || self.light.contains_key(id) || self.rollups.contains_key(id),
            Chain::Solana(genesis) => self.solana.get(genesis).is_some_and(|p| !p.is_empty()),
            // A node follows its own ledger, and no other.
            Chain::Ledger(_) => false,
        }
    }

    /// Whether somebody could show what `p` reads: its feed is of this ledger, or of a chain that the network follows, and of Solana in the slots that the configuration names.
    fn reaches(&self, p: &Path) -> Result<(), Refused> {
        let Some(c) = chain_of(&p.feed) else { return Ok(()) };
        if !self.follows(&c) {
            return Err(Refused::NotFollowed(c));
        }
        if let Chain::Solana(genesis) = c {
            let (from, to) = (p.window.start, p.window.end());
            // They are in a row.
            if ![from, to].iter().all(|t| self.solana[&genesis].contains_key(t)) {
                return Err(Refused::NotPinned { genesis, from, to });
            }
        }
        Ok(())
    }

    /// The chains beside the ledger its market is in of which nobody could show what `rule` reads.
    pub fn lacks(&self, rule: &Rule) -> BTreeSet<Chain> {
        rule.paths().iter().filter(|p| self.reaches(p).is_err()).filter_map(|p| chain_of(&p.feed)).collect()
    }

    /// Whether somebody could show all that `rule` reads.
    pub fn admits(&self, rule: &Rule) -> Result<(), Refused> {
        rule.paths().iter().try_for_each(|p| self.reaches(p))
    }
}

/// The chain that a feed is of, where that is not the ledger its market is in.
pub fn chain_of(f: &Feed) -> Option<Chain> {
    match f {
        Feed::Ledger { inst: Feed::HERE, .. } => None,
        Feed::Ledger { inst, .. } => Some(Chain::Ledger(*inst)),
        Feed::Solana { chain, .. } => Some(Chain::Solana(*chain)),
        Feed::Evm { chain, .. } => Some(Chain::Ethereum(*chain)),
    }
}

// --- What is refused ---

/// Why a node takes nothing of a chain from an action.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Refused {
    /// The network's configuration names no checkpoint of this chain.
    NotFollowed(Chain),
    /// The configuration does not name all of these slots of Solana, and no others are ever taken.
    NotPinned { genesis: [u8; 32], from: u64, to: u64 },
    /// Neither a checkpoint of the configuration nor the parent that a header already taken names.
    NotFinal { chain: Chain, named: [u8; 32] },
    /// Nothing of the chain was brought so far.
    Unanchored(Chain),
    /// A step of Ethereum's light client that does not check.
    Step(NoStep),
    /// Not the block that a rollup's contract holds for final.
    Rollup(String),
    /// A block that is followed already.
    Again { chain: Chain, number: u64 },
    /// Headers that do not hang together under what they were sent under, or that say another state than is followed.
    Headers(String),
    /// Not the anchor of a slot, or of another slot than the one after the last.
    Slot(String),
    /// More than one action brings, or than a network keeps of a chain.
    TooMuch(&'static str),
    /// Bytes that are not what the action says they are.
    Malformed(&'static str),
    /// Evidence that the market's rule does not ask, or that it has already.
    NotAsked,
    /// Evidence that does not check against what is followed.
    NotShown(String),
    /// A market about a state that is followed already: whoever opens it knows its number.
    Known { chain: Chain, time: u64 },
}

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let name = |c: &Chain| match c {
            Chain::Ethereum(id) => format!("Ethereum's chain {id}"),
            Chain::Solana(genesis) => format!("the chain of Solana whose genesis is {}", hex::encode(genesis)),
            Chain::Ledger(inst) => format!("the ledger {}", hex::encode(inst.iter().flat_map(|w| w.to_le_bytes()).collect::<Vec<_>>())),
        };
        match self {
            Refused::NotFollowed(c) => write!(f, "this network does not follow {}: its configuration names no checkpoint of it", name(c)),
            Refused::NotPinned { genesis, from, to } => write!(f, "nobody could show slots {from} to {to} of {}: this network's configuration does not name the anchors of them all", name(&Chain::Solana(*genesis))),
            Refused::NotFinal { chain, named } => write!(f, "{} is no checkpoint of {} in this network's configuration, and no header that it follows names it for its parent", hex::encode(named), name(chain)),
            Refused::Unanchored(c) => write!(f, "nothing of {} was brought to this network yet", name(c)),
            Refused::Step(why) => write!(f, "not a step of Ethereum's light client: {why}"),
            Refused::Rollup(why) => write!(f, "not what the rollup's contract holds for final: {why}"),
            Refused::Again { chain, number } => write!(f, "block {number} of {}, which this network follows already", name(chain)),
            Refused::Headers(why) => write!(f, "headers that do not hang together under what they were sent under: {why}"),
            Refused::Slot(why) => write!(f, "not the anchor of the next slot: {why}"),
            Refused::TooMuch(what) => write!(f, "too much: {what}"),
            Refused::Malformed(what) => write!(f, "not {what}"),
            Refused::NotAsked => write!(f, "evidence that the market does not ask, or has already"),
            Refused::NotShown(why) => write!(f, "evidence that does not check against what this network follows: {why}"),
            Refused::Known { chain, time } => write!(f, "a market on what {} said at {time}, which this network follows already", name(chain)),
        }
    }
}

impl From<Refused> for String {
    fn from(r: Refused) -> String {
        r.to_string()
    }
}

// --- What is followed ---

/// Exact Ethereum samples of open markets, derived from their rules, never persisted.
#[derive(Default)]
pub(crate) struct Watched(BTreeMap<u64, BTreeSet<u64>>);

impl Watched {
    pub(crate) fn of<'a>(rules: impl Iterator<Item = &'a Rule>) -> Self {
        let mut watched = Self::default();
        for path in rules.flat_map(Rule::paths) {
            if let Feed::Evm { chain, .. } = &path.feed {
                watched.0.entry(*chain).or_default().extend(path.window.times());
            }
        }
        watched
    }

    pub(crate) fn heights(&self, chain: u64) -> Option<&BTreeSet<u64>> {
        self.0.get(&chain)
    }
}

/// The blocks of one chain of Ethereum that a network follows.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Ethereum {
    pub blocks: Blocks,
    /// The parents that the lowest headers taken name, each with the number that its block has: headers go on under one of them as under a checkpoint.
    pub below: BTreeMap<[u8; 32], u64>,
    /// Who signs now, once a step was taken.
    pub light: Option<Light>,
}

struct PreparedFollow {
    head: [u8; 32],
    entries: Vec<(u64, BlockAnchor)>,
    last_number: u64,
    last_parent: [u8; 32],
    told: Value,
}

/// A validated anchor delta ready to apply in place to [`Followed`] with zero map cloning.
pub(crate) struct PreparedAnchor(PreparedKind);

enum PreparedKind {
    Ethereum { chain_id: u64, follow: PreparedFollow },
    Beacon { chain_id: u64, light: Light, follow: Option<PreparedFollow>, told: Value },
    Rollup { chain_id: u64, follow: PreparedFollow },
    Solana { genesis: [u8; 32], anchor: LightClientSlotAnchor, told: Value },
}

impl Ethereum {
    /// Validate `headers` under `head` without mutating `self`.
    fn prepare_follow(existing: Option<&Blocks>, head: &[u8; 32], headers: &[Vec<u8>], numbered: Option<u64>) -> Result<PreparedFollow, Refused> {
        let empty = Blocks::default();
        let blocks = existing.unwrap_or(&empty);
        let (entries, last) = blocks.parse_chain(head, headers).map_err(Refused::Headers)?.ok_or(Refused::TooMuch("no header"))?;
        let first = last.number + (headers.len() as u64 - 1);
        if numbered.is_some_and(|n| n != first) {
            return Err(Refused::Headers("a header of another chain".into()));
        }
        let told = json!({ "from": dec(first), "to": dec(last.number), "below": hex::encode(last.parent) });
        Ok(PreparedFollow { head: *head, entries, last_number: last.number, last_parent: last.parent, told })
    }

    /// Apply a pre-validated [`PreparedFollow`] in place.
    fn apply_follow(&mut self, pf: PreparedFollow) {
        self.blocks.insert_parsed(pf.entries);
        self.below.remove(&pf.head);
        if let Some(before) = pf.last_number.checked_sub(1).filter(|n| self.blocks.state_root(*n).is_none()) {
            self.below.insert(pf.last_parent, before);
        }
    }

    /// Keep the newest blocks after reserving space for samples still needed for settlement.
    fn forget(&mut self, watched: Option<&BTreeSet<u64>>) {
        if self.blocks.len() <= MOST_BLOCKS {
            return;
        }
        // Blocks::keep trims a prefix. Save only the watched entries in that prefix.
        let mut excess = self.blocks.len() - MOST_BLOCKS;
        let mut saved = Vec::new();
        if let Some(heights) = watched {
            for (n, _) in self.blocks.iter() {
                if heights.contains(&n) {
                    saved.push((n, *self.blocks.block(n).expect("iterated block")));
                } else {
                    excess -= 1;
                    if excess == 0 {
                        break;
                    }
                }
            }
            // Even if all heights are watched, respect the cap, preferring newer samples.
            if excess != 0 {
                saved.drain(..excess);
            }
        }
        self.blocks.keep(MOST_BLOCKS - saved.len());
        self.blocks.insert_parsed(saved);
        self.below.retain(|_, n| n.checked_add(1).is_some_and(|child| self.blocks.state_root(child).is_some()));
    }
}

/// What a network follows of other chains. It is in the state of the ledger, so every node has the same.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Followed {
    pub ethereum: BTreeMap<u64, Ethereum>,
    pub solana: BTreeMap<[u8; 32], Slots>,
}

/// Something of a chain that somebody brings to the network.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "chain", rename_all = "snake_case")]
pub enum Anchor {
    /// Headers of Ethereum's chain `chain_id`: the first has the hash `under_hex`, which is a checkpoint or the parent that a header already taken names, and each of the others is the parent
    /// of the one before it.
    Ethereum { chain_id: u64, under_hex: String, headers_hex: Vec<String> },
    /// A step of the light client of Ethereum's chain `chain_id`, and headers from the block that it makes final down. Without headers the network learns who signs next, and no block.
    Beacon { chain_id: u64, step_hex: String, headers_hex: Vec<String> },
    /// The block of the rollup `chain_id` that its contract holds for final in the state after the block `at` of the chain that it settles to, and headers from the one before it down.
    Rollup { chain_id: u64, at: u64, proof: RollupProof, headers_hex: Vec<String> },
    /// The anchor of a slot of Solana that is a checkpoint, and the slot after the last that was brought.
    Solana { genesis_hex: String, anchor_hex: String },
}

/// Headers as an action has them.
fn headers(l: &[String]) -> Result<Vec<Vec<u8>>, Refused> {
    if l.len() > MOST_HEADERS {
        return Err(Refused::TooMuch("more headers than an action brings"));
    }
    let one = |h: &String| hex::decode(h).ok().filter(|b| b.len() <= MOST_HEADER);
    l.iter().map(one).collect::<Option<_>>().ok_or(Refused::Malformed("a header"))
}

impl Followed {
    /// Where the light client of Ethereum's chain `id` is.
    pub fn light<'a>(&'a self, pins: &'a Pins, id: u64) -> Option<&'a Light> {
        let first = pins.light(id)?.first();
        Some(self.ethereum.get(&id).and_then(|e| e.light.as_ref()).unwrap_or(first))
    }

    /// The highest block of Ethereum's chain `id` that is followed, and its state root.
    pub fn highest(&self, id: u64) -> Option<(u64, &[u8; 32])> {
        self.ethereum.get(&id)?.blocks.iter().last()
    }

    /// Validate `a` against `self` and `pins` without cloning `Ethereum` or `Slots` maps.
    pub(crate) fn prepare(&self, pins: &Pins, a: &Anchor) -> Result<PreparedAnchor, Refused> {
        match a {
            Anchor::Ethereum { chain_id, under_hex, headers_hex } => {
                let chain = Chain::Ethereum(*chain_id);
                if !pins.follows(&chain) {
                    return Err(Refused::NotFollowed(chain));
                }
                let under: [u8; 32] = decode_hex_exact("under_hex", under_hex).map_err(|_| Refused::Malformed("the hash of a block"))?;
                let headers = headers(headers_hex)?;
                let existing = self.ethereum.get(chain_id);
                // Under a checkpoint the first header has whatever number it has. Under a header that was taken it has the number before that one's.
                let numbered = match existing.and_then(|e| e.below.get(&under)) {
                    _ if pins.blocks(*chain_id).any(|p| *p == under) => None,
                    Some(n) => Some(*n),
                    None => return Err(Refused::NotFinal { chain, named: under }),
                };
                let blocks = existing.map(|e| &e.blocks);
                let follow = Ethereum::prepare_follow(blocks, &under, &headers, numbered)?;
                let above = blocks.map_or(0, |b| b.count_above(follow.last_number))
                    + follow.entries.iter().filter(|(n, _)| *n > follow.last_number && blocks.is_none_or(|b| b.state_root(*n).is_none())).count();
                if above >= MOST_BLOCKS {
                    return Err(Refused::TooMuch("a block below all those that a network keeps of a chain"));
                }
                Ok(PreparedAnchor(PreparedKind::Ethereum { chain_id: *chain_id, follow }))
            }
            Anchor::Beacon { chain_id, step_hex, headers_hex } => {
                let trust = pins.light(*chain_id).ok_or(Refused::NotFollowed(Chain::Ethereum(*chain_id)))?;
                let bytes = Some(step_hex).filter(|h| h.len() <= 2 * chain_heads::MOST_STEP).and_then(|h| hex::decode(h).ok());
                let step = bytes.and_then(|b| Step::from_bytes(&b)).ok_or(Refused::Malformed("a step of a light client"))?;
                let headers = headers(headers_hex)?;
                let held = self.light(pins, *chain_id).ok_or(Refused::NotFollowed(Chain::Ethereum(*chain_id)))?;
                let (light, block) = step.check(trust, held).map_err(Refused::Step)?;
                let blocks = self.ethereum.get(chain_id).map(|e| &e.blocks);
                let follow = if headers.is_empty() { None } else { Some(Ethereum::prepare_follow(blocks, &block, &headers, None)?) };
                let mut told = follow.as_ref().map_or_else(|| json!({}), |f| f.told.clone());
                told["finalized"] = dec(light.slot);
                Ok(PreparedAnchor(PreparedKind::Beacon { chain_id: *chain_id, light, follow, told }))
            }
            Anchor::Rollup { chain_id, at, proof, headers_hex } => {
                let chain = Chain::Ethereum(*chain_id);
                let rollup = pins.rollup(*chain_id).ok_or(Refused::NotFollowed(chain))?;
                let below = headers(headers_hex)?;
                let parent = self.ethereum.get(&rollup.parent).and_then(|p| p.blocks.block(*at)).ok_or(Refused::Unanchored(Chain::Ethereum(rollup.parent)))?;
                let proof = proof.read().ok_or(Refused::Malformed("the anchor of a rollup"))?;
                let (hash, h) = rollup.anchor_at(parent, &proof).map_err(Refused::Rollup)?;
                let blocks = self.ethereum.get(chain_id).map(|e| &e.blocks);
                if blocks.is_some_and(|b| b.state_root(h.number).is_some()) {
                    return Err(Refused::Again { chain, number: h.number });
                }
                let head = match proof {
                    l2_rollup_finality::Anchor::OpStack(p) => p.header,
                    l2_rollup_finality::Anchor::Orbit(p) => p.header,
                };
                let all: Vec<Vec<u8>> = std::iter::once(head).chain(below).collect();
                let follow = Ethereum::prepare_follow(blocks, &hash, &all, None)?;
                if blocks.map_or(0, |b| b.count_above(h.number)) >= MOST_BLOCKS {
                    return Err(Refused::TooMuch("a block below all those that a network keeps of a chain"));
                }
                Ok(PreparedAnchor(PreparedKind::Rollup { chain_id: *chain_id, follow }))
            }
            Anchor::Solana { genesis_hex, anchor_hex } => {
                let genesis: [u8; 32] = decode_hex_exact("genesis_hex", genesis_hex).map_err(|_| Refused::Malformed("the hash of a genesis"))?;
                let chain = Chain::Solana(genesis);
                let pinned = pins.solana.get(&genesis).filter(|p| !p.is_empty()).ok_or(Refused::NotFollowed(chain))?;
                let bytes = hex::decode(anchor_hex).ok().filter(|b| b.len() <= MOST_ANCHOR).ok_or(Refused::Malformed("the anchor of a slot"))?;
                let named = anchor_digest(&bytes);
                if !pinned.values().any(|p| *p == named) {
                    return Err(Refused::NotFinal { chain, named });
                }
                // The digest is of these bytes: an anchor that reads back as others is not the one that was named.
                let anchor = LightClientSlotAnchor::from_bytes(&bytes).ok().filter(|a| a.to_bytes() == bytes).ok_or(Refused::Malformed("the anchor of a slot"))?;
                if pinned.get(&anchor.slot) != Some(&named) {
                    return Err(Refused::Slot("the configuration names it for another slot".into()));
                }
                if let Some(slots) = self.solana.get(&genesis) {
                    if slots.iter().count() >= MOST_SLOTS {
                        return Err(Refused::TooMuch("more slots than a network keeps of a chain"));
                    }
                    if slots.span().is_some_and(|(_, last)| last.checked_add(1) != Some(anchor.slot)) {
                        return Err(Refused::Slot("not the slot after the last one".into()));
                    }
                }
                let told = json!({ "slot": dec(anchor.slot) });
                Ok(PreparedAnchor(PreparedKind::Solana { genesis, anchor, told }))
            }
        }
    }

    /// Apply a pre-validated [`PreparedAnchor`] in place without cloning.
    pub(crate) fn apply(&mut self, prepared: PreparedAnchor, watched: &Watched) -> Value {
        match prepared.0 {
            PreparedKind::Ethereum { chain_id, follow } | PreparedKind::Rollup { chain_id, follow } => {
                let told = follow.told.clone();
                let e = self.ethereum.entry(chain_id).or_default();
                e.apply_follow(follow);
                e.forget(watched.heights(chain_id));
                told
            }
            PreparedKind::Beacon { chain_id, light, follow, told } => {
                let e = self.ethereum.entry(chain_id).or_default();
                if let Some(f) = follow {
                    e.apply_follow(f);
                }
                e.forget(watched.heights(chain_id));
                e.light = Some(light);
                told
            }
            PreparedKind::Solana { genesis, anchor, told } => {
                self.solana.entry(genesis).or_default().push(anchor).expect("validated by prepare");
                told
            }
        }
    }

    /// Take what `a` brings, where the configuration `pins` makes it final. Nothing is kept of what is refused.
    pub fn take(&mut self, pins: &Pins, a: &Anchor) -> Result<Value, Refused> {
        let prepared = self.prepare(pins, a)?;
        Ok(self.apply(prepared, &Watched::default()))
    }

    /// What a receiver has seen of the chains, beside its own ledger.
    pub fn seen(&self, seen: &mut Seen) {
        seen.evm = self.ethereum.iter().map(|(id, e)| (*id, e.blocks.clone())).collect();
        seen.solana = self.solana.clone();
    }

    /// What `shown` shows of what `rule` asks, by what is followed, for a market of the ledger `here`. Of the ledger's own states a node asks nobody.
    pub fn shows(&self, rule: &Rule, _here: &Root, shown: &Shown) -> Result<Known, Refused> {
        match chain_of(shown.feed()) {
            Some(c @ Chain::Ethereum(id)) => {
                let blocks = &self.ethereum.get(&id).ok_or(Refused::Unanchored(c))?.blocks;
                shown.shows_evm(rule, blocks).map_err(Refused::NotShown)
            }
            Some(c @ Chain::Solana(genesis)) => {
                let slots = self.solana.get(&genesis).ok_or(Refused::Unanchored(c))?;
                shown.shows_solana(rule, slots).map_err(Refused::NotShown)
            }
            Some(Chain::Ledger(_)) | None => Err(Refused::NotAsked),
        }
    }

    /// Whether what `rule` reads of another chain is all still to come: a market on a state that is followed already is one whose number its opener knows.
    pub fn ahead(&self, rule: &Rule) -> Result<(), Refused> {
        for p in rule.paths() {
            let first = p.window.start;
            let known = match &p.feed {
                Feed::Evm { chain, .. } => self.ethereum.get(chain).is_some_and(|e| e.blocks.iter().map(|b| b.0).max().is_some_and(|n| n >= first)),
                Feed::Solana { chain, .. } => self.solana.get(chain).and_then(Slots::span).is_some_and(|(_, last)| last >= first),
                Feed::Ledger { .. } => false,
            };
            if let (true, Some(chain)) = (known, chain_of(&p.feed)) {
                return Err(Refused::Known { chain, time: first });
            }
        }
        Ok(())
    }

    // --- Bytes ---

    /// All of it, for whoever brings more ([`crate::chain_relayer`]).
    pub fn view(&self) -> Value {
        let mut w = BinWriter::new();
        self.write(&mut w);
        json!({ "followed_hex": hex::encode(w.finish()) })
    }

    pub fn write(&self, w: &mut BinWriter) {
        w.u32(self.ethereum.len() as u32);
        for (id, e) in &self.ethereum {
            w.u64(*id);
            let mut b = vec![];
            e.blocks.write(&mut b);
            w.bytes(&b);
            w.u32(e.below.len() as u32);
            for (hash, n) in &e.below {
                w.fixed(hash);
                w.u64(*n);
            }
            w.opt(e.light.as_ref(), |w, l| l.write(w));
        }
        w.u32(self.solana.len() as u32);
        for (genesis, slots) in &self.solana {
            w.fixed(genesis);
            let mut b = vec![];
            slots.write(&mut b);
            w.bytes(&b);
        }
    }

    pub fn read(r: &mut BinReader<'_>) -> Option<Self> {
        let whole = |mut b: &[u8]| Some((Blocks::read(&mut b)?, b.is_empty())).filter(|x| x.1).map(|x| x.0);
        let slots = |mut b: &[u8]| Some((Slots::read(&mut b)?, b.is_empty())).filter(|x| x.1).map(|x| x.0);
        let mut all = Followed::default();
        for _ in 0..r.u32()? {
            let (id, blocks) = (r.u64()?, whole(r.slice(MOST)?)?);
            let below = (0..r.u32()?).map(|_| Some((r.fixed()?, r.u64()?))).collect::<Option<_>>()?;
            let light = r.opt(Light::read)?;
            all.ethereum.insert(id, Ethereum { blocks, below, light });
        }
        for _ in 0..r.u32()? {
            let genesis = r.fixed()?;
            all.solana.insert(genesis, slots(r.slice(MOST)?)?);
        }
        Some(all)
    }
}

#[cfg(all(test, feature = "litesvm-backend"))]
#[path = "chains_tests.rs"]
mod tests;
