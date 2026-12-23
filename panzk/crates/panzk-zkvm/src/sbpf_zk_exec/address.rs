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

/// A number below 2^256, the least word first.
type N = [u64; 4];

/// `2^255 - 19`.
const P: N = [u64::MAX - 18, u64::MAX, u64::MAX, u64::MAX >> 1];
/// `-121665 / 121666`.
const D: N = [0x75eb_4dca_1359_78a3, 0x0070_0a4d_4141_d8ab, 0x8cc7_4079_7779_e898, 0x5203_6cee_2b6f_fe73];

/// A root for each digest of a search, in its order; the last is of one that is no point.
pub type Roots = Vec<[u8; 32]>;

fn sub(a: &N, b: &N) -> (N, bool) {
    let mut borrow = false;
    let r = std::array::from_fn(|i| {
        let (x, c) = a[i].overflowing_sub(b[i]);
        let (x, e) = x.overflowing_sub(borrow as u64);
        borrow = c || e;
        x
    });
    (r, borrow)
}

/// The least number that is `a` modulo `P`.
fn least(mut a: N) -> N {
    // `a` is less than three of `P`.
    while let (r, false) = sub(&a, &P) {
        a = r;
    }
    a
}

/// `a b + c` modulo `P`.
fn mul_add(a: &N, b: &N, c: u64) -> N {
    let mut w = [0u64; 8];
    for i in 0..4 {
        let mut carry = 0u128;
        for j in 0..4 {
            carry += w[i + j] as u128 + a[i] as u128 * b[j] as u128;
            w[i + j] = carry as u64;
            carry >>= 64;
        }
        w[i + 4] = carry as u64;
    }
    // 2^256 is 38. What is over the first four words is below 2^64 after one round, and nothing after three.
    let (mut r, mut high): (N, N) = (std::array::from_fn(|i| w[i]), std::array::from_fn(|i| w[4 + i]));
    let mut more = c as u128;
    for _ in 0..3 {
        for i in 0..4 {
            more += r[i] as u128 + 38 * high[i] as u128;
            r[i] = more as u64;
            more >>= 64;
        }
        (high, more) = ([more as u64, 0, 0, 0], 0);
    }
    debug_assert_eq!(high, [0; 4]);
    least(r)
}

/// `a` to the power `2^k - m`, the exponents that the roots need.
fn pow(a: &N, k: u32, m: u64) -> N {
    let e = sub(&std::array::from_fn(|i| if i as u32 == k / 64 { 1 << (k % 64) } else { 0 }), &[m, 0, 0, 0]).0;
    (0..256).rev().fold([1, 0, 0, 0], |r, i| {
        let r = mul_add(&r, &r, 0);
        if e[i / 64] >> (i % 64) & 1 == 1 { mul_add(&r, a, 0) } else { r }
    })
}

/// A root of `a`, if it has one: `a^((P + 3) / 8)`, or that by a root of -1.
fn root(a: &N) -> Option<N> {
    let r = pow(a, 252, 2);
    let i = pow(&[2, 0, 0, 0], 253, 5);
    [r, mul_add(&r, &i, 0)].into_iter().find(|r| mul_add(r, r, 0) == *a)
}

/// `(y² - 1)(d y² + 1)`, which is a square when there is a point with this `y` (Lean `side`).
fn side(h: &[u8; 32]) -> N {
    let mut y: N = std::array::from_fn(|i| u64::from_le_bytes(h[8 * i..8 * i + 8].try_into().expect("8 bytes")));
    y[3] &= u64::MAX >> 1;
    let y2 = mul_add(&y, &y, 0);
    let less = if y2 == [0; 4] { sub(&P, &[1, 0, 0, 0]).0 } else { sub(&y2, &[1, 0, 0, 0]).0 };
    mul_add(&less, &mul_add(&D, &y2, 1), 0)
}

fn twice(t: &N) -> N {
    mul_add(t, &[2, 0, 0, 0], 0)
}

fn words(b: &[u8; 32]) -> N {
    std::array::from_fn(|i| u64::from_le_bytes(b[8 * i..8 * i + 8].try_into().expect("8 bytes")))
}

fn bytes(n: &N) -> [u8; 32] {
    n.map(u64::to_le_bytes).as_flattened().try_into().expect("32 bytes")
}

/// What shows whether `h` is a point.
fn shown_by(h: &[u8; 32]) -> Option<[u8; 32]> {
    let t = side(h);
    root(&if on_curve(h) { t } else { twice(&t) }).map(|r| bytes(&r))
}

/// Whether `h` is a point, as `r` shows (Lean `shows`); `None` when it shows nothing.
fn shows(h: &[u8; 32], r: &[u8; 32]) -> Option<bool> {
    let (t, r) = (side(h), words(r));
    let s = mul_add(&r, &r, 0);
    if s == t {
        Some(true)
    } else if s == twice(&t) {
        Some(false)
    } else {
        None
    }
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
        let edge = |y: N| bytes(&y);
        let edges = [[0; 4], [1, 0, 0, 0], [2, 0, 0, 0], sub(&P, &[1, 0, 0, 0]).0, P, [u64::MAX - 17, u64::MAX, u64::MAX, u64::MAX >> 1], [u64::MAX; 4]].map(edge);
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
