// SPDX-License-Identifier: AGPL-3.0-or-later
//! A node that does not follow the protocol, for a rehearsal with a lying member. It is an honest node of which what it says is held back, bent or doubled on its way out, by the network's own
//! keys. Only a build with the feature `liars` has it, which no release has; such a build says so in its version, and does as an honest one until [`LIES`] names a lie.

use std::sync::OnceLock;

use dsig_solana_wire::{finality::certified, keccak::HostKeccak256};
use ed25519_dalek::{Signer as _, SigningKey};
use panzk_zkvm::solana_squared::blind_seq::Ballot;

use crate::core::Signed;
use crate::wire::{PeerId, WireMsg};

/// Names the lie of this process.
pub const LIES: &str = "SSQ_LIES";

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Lie {
    /// A member votes, and gives nothing after that: no share, no key of anything sealed, no signature of a header.
    Silent,
    /// A member signs shares and keys that are wrong.
    Bends,
    /// A staker signs another statement for each number it signs, and sends that one to half of the others.
    TwoStatements,
    /// A member votes for another batch too in each round, and says that vote first.
    TwoVotes,
}

/// The lie of this process. A word that is none ends it: a rehearsal with an honest node in a liar's place would show nothing.
pub fn of_this_process() -> Option<Lie> {
    static LIE: OnceLock<Option<Lie>> = OnceLock::new();
    *LIE.get_or_init(|| {
        let word = std::env::var(LIES).ok()?;
        let lie = match word.as_str() {
            "silent" => Lie::Silent,
            "bends" => Lie::Bends,
            "two-statements" => Lie::TwoStatements,
            "two-votes" => Lie::TwoVotes,
            other => panic!("{LIES}={other}: no such lie"),
        };
        eprintln!("this node lies: {word}");
        Some(lie)
    })
}

/// Whether `msg` is held back.
pub fn keeps(lie: Option<Lie>, msg: &WireMsg) -> bool {
    lie == Some(Lie::Silent) && matches!(msg, WireMsg::TicketReleaseReply { .. } | WireMsg::HeaderSignatureReply { .. })
}

/// What a member gives for a locked batch, before it signs it: a byte in the middle is another, so it is as long as before, and reads.
pub fn bent(lie: Option<Lie>, given: Option<Vec<u8>>) -> Option<Vec<u8>> {
    given.map(|mut b| {
        let at = b.len() / 2;
        if lie == Some(Lie::Bends) {
            b.get_mut(at).into_iter().for_each(|x| *x ^= 4);
        }
        b
    })
}

/// What a member votes for beside `b`, in the same round and phase.
pub fn rival(lie: Option<Lie>, b: &Ballot) -> Option<Ballot> {
    (lie == Some(Lie::TwoVotes)).then(|| {
        let mut other = *b;
        other.batch[0] ^= 1;
        other
    })
}

/// The statement that `msg` has this staker's signature of, signed by it for another state too, if it is for `to` to hear that one.
pub fn second(lie: Option<Lie>, key: Option<&SigningKey>, to: PeerId, msg: &WireMsg) -> Option<WireMsg> {
    let (Some(Lie::TwoStatements), Some(key), WireMsg::SignedStatement { signed_hex }) = (lie, key, msg) else { return None };
    let (PeerId::Producer(i) | PeerId::Watchtower(i)) = to else { return None };
    let mut s = Signed::from_bytes(&hex::decode(signed_hex).ok()?).filter(|_| i % 2 == 0)?;
    if s.staker != key.verifying_key().to_bytes() {
        return None;
    }
    s.named.header = [0x66; 32];
    s.named.statement.digest = certified(&HostKeccak256, &s.named.block, &s.named.header);
    s.signature = key.sign(&s.named.statement.to_bytes()).to_bytes();
    Some(WireMsg::SignedStatement { signed_hex: hex::encode(s.to_bytes()) })
}
