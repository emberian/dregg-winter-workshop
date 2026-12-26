// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a node that signs may do at one place of its log: a run, a height and a round. It says one thing there (`PanZk.Zkvm.SignsOnce`): what its log has it says again, and anything else it refuses.

use panzk_zkvm::solana_squared::Digest;

/// What to do with something that is to be signed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HonestDecision {
    /// Another thing was signed there, or the log says nothing of that height any more.
    Refuse,
    /// The log has it: give that again.
    Replay,
    /// Write it to the log, and then sign.
    WriteThenSign,
}

pub fn bytes32_to_words4(b: &[u8; 32]) -> [u64; 4] {
    crate::anchor::bytes32_to_words4(b)
}

/// A name of `bytes` in four words.
pub fn digest_words4(domain: &str, bytes: &[u8]) -> [u64; 4] {
    let d: Digest = dsig_field::keccak::digest50_framed(domain.as_bytes(), &[bytes]);
    bytes32_to_words4(d.first_chunk().expect("32 bytes"))
}

/// Whether what `message` names may be signed at `(run, height, round)`, by the places in the log with the names of what was signed there.
pub fn signs_once_decide(floor: u64, run: u64, height: u64, round: u64, message: &[u64; 4], log: &[(u64, u64, u64, [u64; 4])]) -> HonestDecision {
    if height < floor {
        return HonestDecision::Refuse;
    }
    match log.iter().find(|r| (r.0, r.1, r.2) == (run, height, round)) {
        None => HonestDecision::WriteThenSign,
        Some(r) if r.3 == *message => HonestDecision::Replay,
        Some(_) => HonestDecision::Refuse,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn one_thing_is_signed_at_a_place() {
        let (a, b) = (digest_words4("x", b"a"), digest_words4("x", b"b"));
        let log = [(1, 7, 0, a), (1, 7, 0, b)];
        assert_eq!(signs_once_decide(0, 1, 7, 0, &a, &log), HonestDecision::Replay);
        assert_eq!(signs_once_decide(0, 1, 7, 0, &b, &log), HonestDecision::Refuse, "the first counts");
        assert_eq!(signs_once_decide(8, 1, 7, 0, &a, &log), HonestDecision::Refuse, "below the floor");
        for (run, height, round) in [(2, 7, 0), (1, 8, 0), (1, 7, 1)] {
            assert_eq!(signs_once_decide(0, run, height, round, &b, &log), HonestDecision::WriteThenSign);
        }
    }
}
