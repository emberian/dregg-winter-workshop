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

use dreggference_wire::solana_fill::evidence::state::{Account, Header, header, storage_word};
use dreggference_wire::solana_fill::evidence::{Checkpoint, VerifiedFill, verify};
use dsig_solana_wire::keccak::{HostKeccak256, Keccak256Oracle};

use super::market_evidence::{BlockAnchor, Seen};

fn keccak256_hash(b: &[u8]) -> Word {
    HostKeccak256.keccak256(b)
}

include!("rollup_anchor.rs");

#[path = "finality_leg.rs"]
pub mod leg;

impl Seen {
    /// Take the block that `rollup` holds for final in the state of its parent chain after the block `at`, which this receiver has, and the blocks before it by their `headers`
    /// (Lean `Rollup.follow`). Gives the hash of the last of them and what its header says. Nothing is kept of what is refused.
    pub fn follow_rollup(&mut self, rollup: &Rollup, at: u64, a: &Anchor, headers: &[Vec<u8>]) -> Result<(Word, Header), String> {
        let parent = self.evm.get(&rollup.parent).and_then(|b| b.block(at)).ok_or("a block of the parent chain that this receiver does not have")?;
        let (hash, h) = rollup.anchor_at(parent, a)?;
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

#[path = "finality_port.rs"]
pub mod port;
