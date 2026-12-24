// SPDX-License-Identifier: AGPL-3.0-or-later
//! An address of a program, looked for by the program itself (`sol_try_find_program_address`, Anchor's `bump`): what shows that the record of the search is right.
//!
//! The runtime hashes the seeds with 255, 254, … after them until the digest is no point of the curve of Ed25519. A record has the seeds, the address and the
//! number, and whoever checks it hashes as often. Whether each digest is a point they do not decide, which takes 254 squarings: they are given a root, and square it
//! (Lean `Ed25519Square.shows_sound`, `SbpfAddressRecord.answer_is_builtin`). With `t = (y² - 1)(d y² + 1)`, a digest that is a point has a root of `t`, and one that is
//! none a root of `2 t`, since 2 is no square.

use super::SbpfShardInput;
use super::cpi::SbpfCallRecord;
use super::syscalls::{is_derivation, on_curve};
use private_runtime::curve;

/// A root for each digest of a search, in its order; the last is of one that is no point.
pub type Roots = Vec<[u8; 32]>;

fn words(b: &[u8; 32]) -> [u64; 4] {
    std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

/// What shows whether `h` is a point.
pub(crate) fn shown_by(h: &[u8; 32]) -> Option<[u8; 32]> {
    curve::shown_by(&words(h), on_curve(h)).map(|r| r.map(u64::to_le_bytes).as_flattened().try_into().expect("32 bytes"))
}

/// Whether `h` is a point, as `r` shows; `None` when it shows nothing.
fn shows(h: &[u8; 32], r: &[u8; 32]) -> Option<bool> {
    curve::shows(&words(h), &words(r))
}

/// The roots for the record `r` of a run of `input`.
pub fn roots(input: &SbpfShardInput, r: &SbpfCallRecord) -> Option<Roots> {
    let mut all = Roots::new();
    let mut curve = |h: &[u8; 32]| {
        all.push(shown_by(h)?);
        Some(on_curve(h))
    };
    is_derivation(input, r, &mut curve).then_some(all)
}

/// Whether the record `r` of a run of `input` is what the runtime does, as `roots` show.
pub fn is_shown(input: &SbpfShardInput, r: &SbpfCallRecord, roots: &Roots) -> bool {
    let mut left = roots.iter();
    is_derivation(input, r, &mut |h| shows(h, left.next()?)) && left.next().is_none()
}

#[cfg(test)]
mod tests {
    use super::*;
    use sha2::{Digest, Sha256};

    /// The roots decide as the runtime does, for digests and for the least and the last `y`, and no root shows the opposite.
    #[test]
    fn a_root_decides_as_the_runtime() {
        let mut seen = [0; 2];
        let edge = |y: [u64; 4]| y.map(u64::to_le_bytes).as_flattened().try_into().unwrap();
        let near = |low| [low, u64::MAX, u64::MAX, u64::MAX >> 1];
        let edges = [[0; 4], [1, 0, 0, 0], [2, 0, 0, 0], near(u64::MAX - 19), near(u64::MAX - 18), near(u64::MAX - 17), [u64::MAX; 4]].map(edge);
        for h in (0..400u32).map(|i| Sha256::digest(i.to_le_bytes()).into()).chain(edges) {
            let r = shown_by(&h).expect("a root");
            assert_eq!(shows(&h, &r), Some(on_curve(&h)), "{h:?}");
            seen[on_curve(&h) as usize] += 1;
            let mut other = r;
            other[5] ^= 1;
            assert_eq!(shows(&h, &other), None);
        }
        assert!(seen.iter().all(|n| *n > 100), "{seen:?}");
    }
}
