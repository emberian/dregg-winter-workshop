// SPDX-License-Identifier: AGPL-3.0-or-later
//! Blocks of Base and of Robinhood Chain, from a final state of Ethereum's (Lean `Dreggference.Finality.RollupL2Bridge`).
//!
//! Both chains settle to Ethereum, so a final state of Ethereum's has in it which of their blocks the rollup's contract took for final. A receiver that has such a state root in
//! [`Seen`] opens that and gets the hash of an L2 block, and from its header down the state roots of the chain ([`Seen::follow_rollup`]). Markets then read the chain as they read
//! Ethereum, and a fill there is read from its receipts ([`fill`]). Nobody is asked which fill was made.
//!
//! * **Base** ([`OpStackAnchorProof`]): the `AnchorStateRegistry` keeps the address of its anchor game. The game is a clone, and its root claim is among the immutable arguments in its
//!   code: `keccak256(0³² ‖ stateRoot ‖ messagePasserStorageRoot ‖ blockHash)`.
//! * **Robinhood Chain** ([`ArbitrumOrbitConfirmProof`]), Nitro with BoLD: the rollup keeps the hash of its last confirmed assertion, which has the L2 block's hash and its send root in
//!   it. A rollup before BoLD keeps `keccak256(blockHash ‖ sendRoot)` in each node from its creation on, confirmed or not, so that word alone is no evidence and is not taken.
//!
//! The contracts, and the words of their storage that say which code they run, are the receiver's ([`Rollup`]). Whoever may upgrade them can change what they mean; proofs are then
//! refused, for those words are others, until the receiver takes new ones.

use dreggference_wire::solana_fill::evidence::state::{Header, code_hash, header, storage_word};
use dreggference_wire::solana_fill::evidence::{Checkpoint, VerifiedFill, verify};
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};

use super::market_evidence::Seen;

pub const CHAIN_ID_ETHEREUM: u64 = 1;
pub const CHAIN_ID_SEPOLIA: u64 = 11_155_111;
pub const CHAIN_ID_BASE: u64 = 8_453;
pub const CHAIN_ID_BASE_SEPOLIA: u64 = 84_532;
pub const CHAIN_ID_ROBINHOOD: u64 = 4_663;
pub const CHAIN_ID_ROBINHOOD_TESTNET: u64 = 46_630;

type Word = [u8; 32];
type Address = [u8; 20];
/// The nodes of a trie from its root down, as `eth_getProof` gives them.
pub type Nodes = Vec<Vec<u8>>;

fn keccak256_hash(b: &[u8]) -> Word {
    HostKeccak256.keccak256(b)
}

const fn nibble(c: u8) -> u8 {
    match c {
        b'0'..=b'9' => c - b'0',
        b'a'..=b'f' => c - b'a' + 10,
        _ => panic!("a digit"),
    }
}

/// `N` bytes in hexadecimal.
const fn hex<const N: usize>(s: &str) -> [u8; N] {
    let (s, mut out, mut i) = (s.as_bytes(), [0; N], 0);
    assert!(s.len() == 2 * N);
    while i < N {
        out[i] = nibble(s[2 * i]) << 4 | nibble(s[2 * i + 1]);
        i += 1;
    }
    out
}

/// An address as a word of storage has it.
const fn word_of(a: Address) -> Word {
    let (mut w, mut i) = ([0; 32], 0);
    while i < 20 {
        w[12 + i] = a[i];
        i += 1;
    }
    w
}

const fn small(n: u8) -> Word {
    let mut w = [0; 32];
    w[31] = n;
    w
}

/// Where a proxy keeps the address of its code (ERC-1967), and Nitro's rollup that of the code for everybody but its administrator.
const IMPLEMENTATION: Word = hex("360894a13ba1a3210667c828492db98dca3e2076cc3735a920a3ca505d382bbc");
const SECONDARY: Word = hex("2b1dbce74324248c222f0ec2d5ed7bd323cfc425b336f0253c5ccfda7265546d");

/// The bytes of a game's code before its immutable arguments: a clone that delegates to an implementation.
pub const CLONE: usize = 98;

const fn game_clone(implementation: Address) -> [u8; CLONE] {
    let mut c: [u8; CLONE] = hex(concat!(
        "36602c57343d527f9e4ac34f21c619cefc926c8bd93b54bf5a39c7ab2127a895af1cc0691d7e3dff593da1005b363d3d373d3d3d3d61030a806062363936013d73",
        "0000000000000000000000000000000000000000",
        "5af43d3d93803e606057fd5bf3"
    ));
    let mut i = 0;
    while i < 20 {
        c[65 + i] = implementation[i];
        i += 1;
    }
    c
}

/// Where a rollup says which of its blocks is final (Lean `Settlement`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Settlement {
    OpStack {
        registry: Address,
        /// Slots of the registry and the words in them that say which code it runs.
        logic: &'static [(Word, Word)],
        /// Where the registry keeps the address of its anchor game.
        anchor: Word,
        clone: [u8; CLONE],
    },
    Orbit {
        rollup: Address,
        logic: &'static [(Word, Word)],
        /// Where the rollup keeps the hash of its last confirmed assertion.
        confirmed: Word,
    },
}

/// A rollup, the chain it settles to, and its contracts there as the receiver has them (Lean `Rollup`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rollup {
    pub chain: u64,
    pub parent: u64,
    pub settlement: Settlement,
}

const NITRO: &[(Word, Word)] = &[
    (IMPLEMENTATION, word_of(hex("ab7a44ce7e66963d2116dce74ab63eef88266c82"))),
    (SECONDARY, word_of(hex("edc23dfc7d1e57ec07ea5ff7419634dbae08ed2c"))),
];

/// Base, by the contracts on Ethereum's mainnet of December 2026 (`AnchorStateRegistry` 3.7.0).
pub const BASE: Rollup = Rollup {
    chain: CHAIN_ID_BASE,
    parent: CHAIN_ID_ETHEREUM,
    settlement: Settlement::OpStack {
        registry: hex("909f6cf47ed12f010a796527f562bfc26c7f4e72"),
        logic: &[(IMPLEMENTATION, word_of(hex("4483f964f6711cb55f633820ed174e780369b99d")))],
        anchor: small(2),
        clone: game_clone(hex("25bc6cc6b8731d038d87c5ca1cb707f16f927f46")),
    },
};

/// Base Sepolia, by those on Sepolia.
pub const BASE_SEPOLIA: Rollup = Rollup {
    chain: CHAIN_ID_BASE_SEPOLIA,
    parent: CHAIN_ID_SEPOLIA,
    settlement: Settlement::OpStack {
        registry: hex("2ff5cc82dbf333ea30d8ee462178ab1707315355"),
        logic: &[(IMPLEMENTATION, word_of(hex("b1cc9f8422042eda9eb36a408002517d7c772ac7")))],
        anchor: small(2),
        clone: game_clone(hex("bd53275ae41202c3eca97cbb1bdb7c8db5b4ea19")),
    },
};

/// Robinhood Chain, by the contracts on Ethereum's mainnet of December 2026 (Nitro's rollup with BoLD).
pub const ROBINHOOD: Rollup = Rollup {
    chain: CHAIN_ID_ROBINHOOD,
    parent: CHAIN_ID_ETHEREUM,
    settlement: Settlement::Orbit { rollup: hex("23a19d23e89166adedbdcb432518ab01e4272d94"), logic: NITRO, confirmed: small(116) },
};

/// Robinhood Chain's testnet, by those on Sepolia.
pub const ROBINHOOD_TESTNET: Rollup = Rollup {
    chain: CHAIN_ID_ROBINHOOD_TESTNET,
    parent: CHAIN_ID_SEPOLIA,
    settlement: Settlement::Orbit { rollup: hex("dc5f8e399dbd8a9f5f87aec4c23beb12431b386d"), logic: NITRO, confirmed: small(116) },
};

/// What shows the block that an OP Stack chain's registry has for its anchor.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpStackAnchorProof {
    /// The registry's account, a storage path for each word of [`Settlement::OpStack`]'s `logic`, and that of the anchor game.
    pub account: Nodes,
    pub logic: Vec<Nodes>,
    pub anchor: Nodes,
    /// The game's account, and its code.
    pub game: Nodes,
    pub code: Vec<u8>,
    /// What the root claim is of, besides the version, which is zero.
    pub state_root: Word,
    pub message_passer_root: Word,
    pub block_hash: Word,
    /// The L2 block's header.
    pub header: Vec<u8>,
}

/// What shows the block of a Nitro chain's last confirmed assertion.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArbitrumOrbitConfirmProof {
    /// The rollup's account, a storage path for each word of [`Settlement::Orbit`]'s `logic`, and that of the confirmed assertion.
    pub account: Nodes,
    pub logic: Vec<Nodes>,
    pub confirmed: Nodes,
    /// What the assertion's hash is of (`AssertionCreated` has it all).
    pub parent_assertion: Word,
    pub block_hash: Word,
    pub send_root: Word,
    pub inbox_position: u64,
    pub position_in_message: u64,
    pub end_history_root: Word,
    pub inbox_acc: Word,
    /// The L2 block's header.
    pub header: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Anchor {
    OpStack(OpStackAnchorProof),
    Orbit(ArbitrumOrbitConfirmProof),
}

/// The words of `logic` are in the storage of `account` (Lean `wordsHold`).
fn words_hold(state: &Word, account: &Address, path: &Nodes, logic: &[(Word, Word)], paths: &[Nodes]) -> Result<(), String> {
    if logic.len() != paths.len() {
        return Err("not a path for each word that says which code a contract runs".into());
    }
    for ((slot, word), p) in logic.iter().zip(paths) {
        if storage_word(state, account, slot, path, p)? != *word {
            return Err("the contract runs other code than this receiver knows".into());
        }
    }
    Ok(())
}

impl OpStackAnchorProof {
    fn verify(&self, state: &Word, registry: &Address, logic: &[(Word, Word)], anchor: &Word, clone: &[u8; CLONE]) -> Result<Header, String> {
        words_hold(state, registry, &self.account, logic, &self.logic)?;
        let game = storage_word(state, registry, anchor, &self.account, &self.anchor)?;
        if game[..12] != [0; 12] || game[12..] == [0; 20] {
            return Err("the registry has no anchor game".into());
        }
        let game: Address = game[12..].try_into().expect("20 bytes");
        if code_hash(state, &game, &self.game)? != keccak256_hash(&self.code) {
            return Err("not the anchor game's code".into());
        }
        // The arguments begin with the address of the game's creator and its root claim.
        let claim = self.code.strip_prefix(clone).and_then(|a| a.get(20..52)).ok_or("a game of another kind than this receiver knows")?;
        if keccak256_hash(&[[0; 32], self.state_root, self.message_passer_root, self.block_hash].concat()) != claim {
            return Err("not what the game's root claim is of".into());
        }
        let h = header(&self.header, &self.block_hash)?;
        if h.state != self.state_root {
            return Err("the header has another state than the root claim".into());
        }
        Ok(h)
    }
}

impl ArbitrumOrbitConfirmProof {
    /// The assertion's hash: of the one before, of `abi.encode` of the state after it, whose machine finished (status 1), and of the inbox.
    fn assertion(&self) -> Word {
        let number = |n: u64| {
            let mut w = [0; 32];
            w[24..].copy_from_slice(&n.to_be_bytes());
            w
        };
        let state = [self.block_hash, self.send_root, number(self.inbox_position), number(self.position_in_message), small(1), self.end_history_root];
        keccak256_hash(&[self.parent_assertion, keccak256_hash(state.as_flattened()), self.inbox_acc].concat())
    }

    fn verify(&self, state: &Word, rollup: &Address, logic: &[(Word, Word)], confirmed: &Word) -> Result<Header, String> {
        words_hold(state, rollup, &self.account, logic, &self.logic)?;
        if storage_word(state, rollup, confirmed, &self.account, &self.confirmed)? != self.assertion() {
            return Err("not the assertion that the rollup confirmed last".into());
        }
        Ok(header(&self.header, &self.block_hash)?)
    }
}

impl Anchor {
    fn block(&self) -> (&Word, &Vec<u8>) {
        match self {
            Anchor::OpStack(p) => (&p.block_hash, &p.header),
            Anchor::Orbit(p) => (&p.block_hash, &p.header),
        }
    }
}

impl Rollup {
    /// The block that the rollup's contract holds for final in the state `state` of the chain it settles to (Lean `Rollup.anchor`): its hash and what its header says.
    pub fn anchor(&self, state: &Word, a: &Anchor) -> Result<(Word, Header), String> {
        let h = match (&self.settlement, a) {
            (Settlement::OpStack { registry, logic, anchor, clone }, Anchor::OpStack(p)) => p.verify(state, registry, logic, anchor, clone)?,
            (Settlement::Orbit { rollup, logic, confirmed }, Anchor::Orbit(p)) => p.verify(state, rollup, logic, confirmed)?,
            _ => return Err("a proof for a rollup of another kind".into()),
        };
        Ok((*a.block().0, h))
    }
}

impl Seen {
    /// Take the block that `rollup` holds for final in the state of its parent chain after the block `at`, which this receiver has, and the blocks before it by their `headers`
    /// (Lean `Rollup.follow`). Gives the hash of the last of them and what its header says. Nothing is kept of what is refused.
    pub fn follow_rollup(&mut self, rollup: &Rollup, at: u64, a: &Anchor, headers: &[Vec<u8>]) -> Result<(Word, Header), String> {
        let state = self.evm.get(&rollup.parent).and_then(|b| b.state_root(at)).ok_or("a block of the parent chain that this receiver does not have")?;
        let (hash, h) = rollup.anchor(state, a)?;
        let empty = super::market_evidence::Blocks::default();
        let blocks = self.evm.get(&rollup.chain).unwrap_or(&empty);
        let tip = super::market_evidence::BlockAnchor {
            hash,
            state_root: h.state,
        };

        if blocks.block(h.number).is_some_and(|old| *old != tip) {
            return Err("a header of another chain".into());
        }

        let (mut entries, last) = blocks
            .parse_chain(&h.parent, headers)?
            .unwrap_or_else(|| (Vec::new(), h));

        if entries.first().is_some_and(|(number, _)| {
            number.checked_add(1) != Some(h.number)
        }) {
            return Err("a header of another chain".into());
        }

        let last_hash = entries.last().map_or(hash, |(_, a)| a.hash);
        entries.push((h.number, tip));

        self.evm.entry(rollup.chain)
            .or_default()
            .insert_parsed(entries);

        Ok((last_hash, last))
    }
}

/// The fill that `evidence` shows in the block with the hash `block` of the rollup's chain (Lean `verifyFill`), as [`Seen::follow_rollup`] gave it. The vault and the hash of its code
/// are the receiver's, and it compares the order with its own.
pub fn fill(rollup: &Rollup, block: &Word, vault: &Address, code: &Word, evidence: &[u8]) -> Result<VerifiedFill, String> {
    Ok(verify(&Checkpoint { block_hash: *block, chain_id: rollup.chain, vault: *vault, code_hash: *code }, evidence)?)
}

#[cfg(test)]
#[path = "l2_rollup_finality_tests.rs"]
mod tests;
