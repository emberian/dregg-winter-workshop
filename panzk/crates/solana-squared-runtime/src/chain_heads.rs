// SPDX-License-Identifier: AGPL-3.0-or-later
//! What makes a block of another chain final for a network after it was configured: a step of Ethereum's light client, and the anchor of a rollup in a state of Ethereum's.
//!
//! Every node checks these alike in a batch ([`crate::chains::Followed::take`]), so whoever brings one is not trusted ([`crate::chain_relayer`]).
//!
//! **A step** ([`Step`]) is one update of Ethereum's sync committee. The configuration names a committee and its period ([`LightConfig`]), and from there on the ledger's state has the committee
//! that signs ([`Light`]). A step is taken where 342 of the committee's 512 keys signed a beacon header, whose state has the finalized header, whose body has the hash of the execution block. The
//! slots, periods and the quorum are judged by the compiled Lean decision `Dreggference.Finality.Scalar.observed64`, and the signature by `dreggference_sync_bls`.
//!
//! The next committee is learned apart from finality. The update by which most signed names it, and that is seldom the newest of its period, so a ledger that already follows a later block
//! still takes it. The decision is asked from the first slot of the period on, and [`Step::check`] itself has the ledger's slot never go back.
//!
//! **What a step does not say is when it was made.** A ledger has no clock but its batches, so the window of trust is measured from the step's own signature. A network that followed nothing for
//! months would take a step by keys that were sold since, as a light client does that was switched off so long. Its configuration then names a new committee.

use std::fmt;

use dreggference_eth_decision::{Clock, Observation, decide, reason};
use dreggference_sync_bls as bls;
use panzk_zkvm::solana_squared::l2_rollup_finality::{Anchor as Settled, ArbitrumOrbitConfirmProof, BASE, BASE_SEPOLIA, OpStackAnchorProof, ROBINHOOD, ROBINHOOD_TESTNET, Rollup};
use serde::{Deserialize, Serialize};
use sha2::{Digest as _, Sha256};

use crate::config::decode_hex_exact;
use crate::wire::{BinReader, BinWriter};

pub type Word = [u8; 32];

/// Slots of Ethereum that one committee signs.
pub const PERIOD: u64 = 8_192;
const KEYS: usize = 512;
/// The compressed keys of a committee, and the key of them all together.
pub const COMMITTEE: usize = 48 * (KEYS + 1);
/// A beacon header: slot, proposer, and the roots of parent, state and body.
pub const HEADER: usize = 112;
/// The bytes of a step.
pub const MOST_STEP: usize = 1 << 15;

// --- What the configuration names ---

/// Where a fork of the beacon chain has what a step opens.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum Layout {
    Fulu,
    Gloas,
}

impl Layout {
    /// Of the execution block's hash in a block's body.
    pub fn execution(self) -> u64 {
        match self {
            Layout::Fulu => 25 * 32 + 12,
            Layout::Gloas => 2_856,
        }
    }

    /// Of the finalized header's root in a state.
    fn finality(self) -> u64 {
        match self {
            Layout::Fulu => 169,
            Layout::Gloas => 735,
        }
    }

    /// Of the next committee's root in a state.
    fn next(self) -> u64 {
        match self {
            Layout::Fulu => 87,
            Layout::Gloas => 2_946,
        }
    }
}

/// A fork of the beacon chain, from its first slot on.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct ForkConfig {
    pub slot: u64,
    pub version_hex: String,
    pub layout: Layout,
}

fn window() -> u64 {
    2 * PERIOD
}

/// The committee of Ethereum that a network begins with. Anybody compares `committee_root_hex` with the chain: it is the SSZ root of the committee of the period that `slot` is in.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LightConfig {
    pub slot: u64,
    pub committee_root_hex: String,
    pub genesis_validators_root_hex: String,
    /// Slots that a step may be signed after the first of the period it goes on from.
    #[serde(default = "window")]
    pub window: u64,
    /// In their order.
    pub forks: Vec<ForkConfig>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Fork {
    slot: u64,
    version: [u8; 4],
    layout: Layout,
}

/// The same, read.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Trust {
    first: Light,
    genesis: Word,
    window: u64,
    forks: Vec<Fork>,
}

impl Trust {
    pub fn of(c: &LightConfig) -> Result<Self, String> {
        let fork = |f: &ForkConfig| Ok(Fork { slot: f.slot, version: decode_hex_exact("version_hex", &f.version_hex)?, layout: f.layout });
        let forks = c.forks.iter().map(fork).collect::<Result<Vec<_>, String>>()?;
        if forks.is_empty() || !forks.is_sorted_by(|a, b| a.slot < b.slot) {
            return Err("forks: at least one, each after the one before".into());
        }
        Ok(Trust {
            first: Light { slot: c.slot, committee: decode_hex_exact("committee_root_hex", &c.committee_root_hex)?, next: None },
            genesis: decode_hex_exact("genesis_validators_root_hex", &c.genesis_validators_root_hex)?,
            window: c.window,
            forks,
        })
    }

    /// Where a network begins that has taken no step yet.
    pub fn first(&self) -> &Light {
        &self.first
    }

    /// A committee signs by the fork of the slot before its signature's.
    fn fork(&self, signature: u64) -> Option<&Fork> {
        self.forks.iter().rev().find(|f| f.slot < signature)
    }

    /// Layout of the fork used for the signing domain.
    pub fn layout(&self, signature: u64) -> Option<Layout> {
        self.fork(signature).map(|f| f.layout)
    }

    /// Each header opens fields of the fork at its own slot, even across an upgrade.
    pub(crate) fn header_layout(&self, slot: u64) -> Option<Layout> {
        self.forks.iter().rev().find(|f| f.slot <= slot).map(|f| f.layout)
    }
}

/// The rollup with this chain id, by its contracts on Ethereum as this program has them.
pub fn rollup(chain: u64) -> Option<&'static Rollup> {
    [&BASE, &BASE_SEPOLIA, &ROBINHOOD, &ROBINHOOD_TESTNET].into_iter().find(|r| r.chain == chain)
}

// --- What the ledger holds ---

/// Ethereum's light client as the ledger's state has it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Light {
    /// The last finalized slot, whose period is the committee's.
    pub slot: u64,
    pub committee: Word,
    /// The committee of the period after, once a step named it.
    pub next: Option<Word>,
}

impl Light {
    pub fn period(&self) -> u64 {
        self.slot / PERIOD
    }

    pub fn write(&self, w: &mut BinWriter) {
        w.u64(self.slot);
        w.fixed(&self.committee);
        w.opt(self.next.as_ref(), BinWriter::fixed);
    }

    pub fn read(r: &mut BinReader<'_>) -> Option<Self> {
        Some(Light { slot: r.u64()?, committee: r.fixed()?, next: r.opt(BinReader::fixed)? })
    }
}

/// Why a step is not taken.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum NoStep {
    /// The configuration lacks a fork for a header or the signing domain.
    Fork,
    /// Keys of another committee than the one that signs in that period.
    Committee,
    /// Of a period whose committee the ledger does not know.
    Period { signed: u64, held: u64 },
    /// It says nothing that the ledger does not have.
    Stale,
    /// The next committee is another than the one that was named before.
    Next,
    /// What the Lean decision has against it.
    Decision(u8),
}

impl NoStep {
    /// Fewer than two thirds of the committee signed.
    pub const QUORUM: NoStep = NoStep::Decision(4);
    /// The slots are not in order, or not after what is final already.
    pub const SLOTS: NoStep = NoStep::Decision(2);
    /// A signature or an opening does not check.
    pub const FORGED: NoStep = NoStep::Decision(6);
}

impl fmt::Display for NoStep {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            NoStep::Fork => write!(f, "a header or the signature predates the configured forks"),
            NoStep::Committee => write!(f, "its keys are not those of the committee that signs then"),
            NoStep::Period { signed, held } => write!(f, "it is signed in period {signed}, and this network knows who signs in {held}"),
            NoStep::Stale => write!(f, "this network has all that it says"),
            NoStep::Next => write!(f, "it names another next committee than was named before"),
            NoStep::Decision(c) => write!(f, "{}", reason(*c)),
        }
    }
}

// --- SSZ ---

pub fn pair(a: &Word, b: &Word) -> Word {
    Sha256::new().chain_update(a).chain_update(b).finalize().into()
}

/// The root of a tree over `leaves`, filled up with zeros.
pub fn tree(mut l: Vec<Word>) -> Word {
    l.resize(l.len().next_power_of_two(), [0; 32]);
    while l.len() > 1 {
        l = l.as_chunks::<2>().0.iter().map(|[a, b]| pair(a, b)).collect();
    }
    l[0]
}

/// The siblings from a leaf up to the root, the leaf's own first.
pub fn opens(leaf: &Word, path: &[Word], mut index: u64, root: &Word) -> bool {
    if index == 0 || path.len() as u32 != index.ilog2() {
        return false;
    }
    let mut x = *leaf;
    for s in path {
        x = if index & 1 == 1 { pair(s, &x) } else { pair(&x, s) };
        index >>= 1;
    }
    x == *root
}

/// Up to 32 bytes as a leaf.
pub fn leaf(b: &[u8]) -> Word {
    let mut w = [0; 32];
    w[..b.len()].copy_from_slice(b);
    w
}

fn key_root(k: &[u8; 48]) -> Word {
    pair(&leaf(&k[..32]), &leaf(&k[32..]))
}

/// The root of the committee whose compressed keys, and the key of all, are `keys`.
pub fn committee_root(keys: &[u8; COMMITTEE]) -> Word {
    let (each, _) = keys.as_chunks::<48>();
    pair(&tree(each[..KEYS].iter().map(key_root).collect()), &key_root(&each[KEYS]))
}

fn header_root(h: &[u8; HEADER]) -> Word {
    tree(vec![leaf(&h[..8]), leaf(&h[8..16]), leaf(&h[16..48]), leaf(&h[48..80]), leaf(&h[80..])])
}

fn slot_of(h: &[u8; HEADER]) -> u64 {
    u64::from_le_bytes(h[..8].try_into().expect("8 bytes"))
}

// --- A step ---

/// A beacon header, and the hash of the execution block in its body.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Beacon {
    pub header: [u8; HEADER],
    pub block: Word,
    pub path: Vec<Word>,
}

impl Beacon {
    pub fn slot(&self) -> u64 {
        slot_of(&self.header)
    }

    fn state(&self) -> Word {
        leaf(&self.header[48..80])
    }

    fn holds(&self, l: Layout) -> bool {
        opens(&self.block, &self.path, l.execution(), &leaf(&self.header[80..]))
    }
}

/// One update of the sync committee.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Step {
    /// The committee's keys, in their order.
    pub keys: Box<[u8; COMMITTEE]>,
    /// What was signed.
    pub attested: Beacon,
    /// What is final by it, and its opening in the state of `attested`.
    pub finalized: Beacon,
    pub finality: Vec<Word>,
    /// The next committee's root, and its opening in the state of `attested`.
    pub next: Option<(Word, Vec<Word>)>,
    pub bits: [u8; KEYS / 8],
    pub signature: [u8; 96],
    pub signed_at: u64,
}

impl Step {
    /// Check it from where the ledger is: the light client after it, and the hash of the execution block that it makes final.
    pub fn check(&self, t: &Trust, held: &Light) -> Result<(Light, Word), NoStep> {
        let fork = t.fork(self.signed_at).ok_or(NoStep::Fork)?;
        let (signed, period) = (self.signed_at / PERIOD, held.period());
        // Within the period from its first slot on, and into the next one from the slot that is final.
        let first = period * PERIOD;
        let (committee, stage, previous) = match held.next {
            _ if signed == period => (held.committee, u8::from(self.next.is_some()), first),
            Some(next) if signed == period + 1 => (next, 2, held.slot),
            _ => return Err(NoStep::Period { signed, held: period }),
        };
        let slot = self.finalized.slot();
        if signed == period {
            if self.next.as_ref().zip(held.next.as_ref()).is_some_and(|(a, b)| a.0 != *b) {
                return Err(NoStep::Next);
            }
            if slot <= held.slot && (self.next.is_none() || held.next.is_some()) {
                return Err(NoStep::Stale);
            }
        }
        let l = t.header_layout(self.attested.slot()).ok_or(NoStep::Fork)?;
        let body = t.header_layout(slot).ok_or(NoStep::Fork)?;
        let state = self.attested.state();
        let finalized = self.finalized.holds(body) && opens(&header_root(&self.finalized.header), &self.finality, l.finality(), &state);
        let shape = self.next.as_ref().is_none_or(|(root, path)| opens(root, path, l.next(), &state));
        let seen = Observation {
            previous,
            stage,
            signature: self.signed_at,
            attested: self.attested.slot(),
            finalized: slot,
            participants: self.bits.iter().map(|b| u64::from(b.count_ones())).sum(),
        };
        let judge = |signature: bool| match decide(Clock { window: t.window, fork_slot: fork.slot }, first, self.signed_at, seen, [true, finalized, self.attested.holds(l), signature, shape]) {
            0 => Ok(()),
            c => Err(NoStep::Decision(c)),
        };
        // The signature is the dearest, and is looked at when nothing else is against the step.
        judge(true)?;
        if committee_root(&self.keys) != committee {
            return Err(NoStep::Committee);
        }
        judge(self.is_signed(&fork.version, &t.genesis))?;
        let after = if signed == period {
            Light { slot: slot.max(held.slot), committee, next: held.next.or(self.next.as_ref().map(|n| n.0)) }
        } else {
            Light { slot, committee, next: self.next.as_ref().map(|n| n.0) }
        };
        Ok((after, self.finalized.block))
    }

    /// What the committee signs, under the domain of sync committees.
    fn message(&self, version: &[u8; 4], genesis: &Word) -> Word {
        signing_root(&self.attested.header, version, genesis)
    }

    fn is_signed(&self, version: &[u8; 4], genesis: &Word) -> bool {
        let message = self.message(version, genesis);
        let (keys, _) = self.keys.as_chunks::<48>();
        let signers = (0..KEYS).filter(|i| self.bits[i / 8] >> (i % 8) & 1 == 1);
        let Some(points) = signers.map(|i| bls::decompress_g1(&keys[i])).collect::<Option<Vec<_>>>() else { return false };
        bls::aggregate(&points).is_some_and(|all| bls::verify(&all, &message, &bls::hints(&message), &self.signature))
    }

    // --- Bytes ---

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = BinWriter::new();
        let path = |w: &mut BinWriter, p: &[Word]| {
            w.u8(p.len() as u8);
            p.iter().for_each(|x| w.fixed(x));
        };
        w.fixed(&*self.keys);
        for b in [&self.attested, &self.finalized] {
            w.fixed(&b.header);
            w.fixed(&b.block);
            path(&mut w, &b.path);
        }
        path(&mut w, &self.finality);
        w.opt(self.next.as_ref(), |w, (root, p)| {
            w.fixed(root);
            path(w, p);
        });
        w.fixed(&self.bits);
        w.fixed(&self.signature);
        w.u64(self.signed_at);
        w.finish()
    }

    pub fn from_bytes(b: &[u8]) -> Option<Self> {
        if b.len() > MOST_STEP {
            return None;
        }
        let mut r = BinReader::new(b);
        let path = |r: &mut BinReader<'_>| (0..r.u8()?).map(|_| r.fixed()).collect::<Option<Vec<Word>>>();
        let beacon = |r: &mut BinReader<'_>| Some(Beacon { header: r.fixed()?, block: r.fixed()?, path: path(r)? });
        let s = Step {
            keys: Box::new(r.fixed()?),
            attested: beacon(&mut r)?,
            finalized: beacon(&mut r)?,
            finality: path(&mut r)?,
            next: r.opt(|r| Some((r.fixed()?, path(r)?)))?,
            bits: r.fixed()?,
            signature: r.fixed()?,
            signed_at: r.u64()?,
        };
        // One step has one form.
        (s.to_bytes() == b).then_some(s)
    }
}

/// What a sync committee signs of the beacon header `h`.
pub fn signing_root(h: &[u8; HEADER], version: &[u8; 4], genesis: &Word) -> Word {
    let mut domain = [0; 32];
    domain[0] = 7;
    domain[4..].copy_from_slice(&pair(&leaf(version), genesis)[..28]);
    pair(&header_root(h), &domain)
}

// --- The anchor of a rollup ---

/// Bytes, in hexadecimal on the wire.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(try_from = "String", into = "String")]
pub struct Hex(pub Vec<u8>);

impl TryFrom<String> for Hex {
    type Error = hex::FromHexError;
    fn try_from(s: String) -> Result<Self, Self::Error> {
        hex::decode(s).map(Hex)
    }
}

impl From<Hex> for String {
    fn from(h: Hex) -> String {
        hex::encode(h.0)
    }
}

/// The nodes of a trie from its root down.
type Nodes = Vec<Hex>;

/// What shows the block that a rollup's contract holds for final ([`Settled`]), as it is sent.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "settles", rename_all = "snake_case")]
pub enum RollupProof {
    OpStack { account: Nodes, logic: Vec<Nodes>, anchor: Nodes, validity: [Nodes; 13], parent_header: Hex, game: Nodes, code: Hex, state_root: Hex, message_passer_root: Hex, block_hash: Hex, header: Hex },
    Orbit {
        account: Nodes,
        logic: Vec<Nodes>,
        confirmed: Nodes,
        parent_assertion: Hex,
        block_hash: Hex,
        send_root: Hex,
        inbox_position: u64,
        position_in_message: u64,
        end_history_root: Hex,
        inbox_acc: Hex,
        header: Hex,
    },
}

fn plain(l: &Nodes) -> Vec<Vec<u8>> {
    l.iter().map(|h| h.0.clone()).collect()
}

fn hexed(l: &[Vec<u8>]) -> Nodes {
    l.iter().cloned().map(Hex).collect()
}

impl RollupProof {
    /// `None` where a word has not its 32 bytes.
    pub fn read(&self) -> Option<Settled> {
        let word = |h: &Hex| Word::try_from(&h.0[..]).ok();
        Some(match self {
            RollupProof::OpStack { account, logic, anchor, validity, parent_header, game, code, state_root, message_passer_root, block_hash, header } => Settled::OpStack(OpStackAnchorProof {
                account: plain(account),
                logic: logic.iter().map(plain).collect(),
                anchor: plain(anchor),
                validity: validity.each_ref().map(plain),
                parent_header: parent_header.0.clone(),
                game: plain(game),
                code: code.0.clone(),
                state_root: word(state_root)?,
                message_passer_root: word(message_passer_root)?,
                block_hash: word(block_hash)?,
                header: header.0.clone(),
            }),
            RollupProof::Orbit { account, logic, confirmed, parent_assertion, block_hash, send_root, inbox_position, position_in_message, end_history_root, inbox_acc, header } => {
                Settled::Orbit(ArbitrumOrbitConfirmProof {
                    account: plain(account),
                    logic: logic.iter().map(plain).collect(),
                    confirmed: plain(confirmed),
                    parent_assertion: word(parent_assertion)?,
                    block_hash: word(block_hash)?,
                    send_root: word(send_root)?,
                    inbox_position: *inbox_position,
                    position_in_message: *position_in_message,
                    end_history_root: word(end_history_root)?,
                    inbox_acc: word(inbox_acc)?,
                    header: header.0.clone(),
                })
            }
        })
    }

    pub fn of(a: &Settled) -> Self {
        let word = |w: &Word| Hex(w.to_vec());
        match a {
            Settled::OpStack(p) => RollupProof::OpStack {
                account: hexed(&p.account),
                logic: p.logic.iter().map(|l| hexed(l)).collect(),
                anchor: hexed(&p.anchor),
                validity: p.validity.each_ref().map(|path| hexed(path)),
                parent_header: Hex(p.parent_header.clone()),
                game: hexed(&p.game),
                code: Hex(p.code.clone()),
                state_root: word(&p.state_root),
                message_passer_root: word(&p.message_passer_root),
                block_hash: word(&p.block_hash),
                header: Hex(p.header.clone()),
            },
            Settled::Orbit(p) => RollupProof::Orbit {
                account: hexed(&p.account),
                logic: p.logic.iter().map(|l| hexed(l)).collect(),
                confirmed: hexed(&p.confirmed),
                parent_assertion: word(&p.parent_assertion),
                block_hash: word(&p.block_hash),
                send_root: word(&p.send_root),
                inbox_position: p.inbox_position,
                position_in_message: p.position_in_message,
                end_history_root: word(&p.end_history_root),
                inbox_acc: word(&p.inbox_acc),
                header: Hex(p.header.clone()),
            },
        }
    }
}
