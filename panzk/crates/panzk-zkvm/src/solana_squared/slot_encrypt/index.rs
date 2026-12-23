// SPDX-License-Identifier: AGPL-3.0-or-later
//! The challenge of member i for a batch: the i-th symbol of a Reed–Solomon
//! codeword of the batch's 256-bit identity, read as a signed monomial ±X^s.
//! Lean `PanZk.Zkvm.SlotEncryption` (`challenge`, `challenge_agreement_le`, `twin_block_stays_sealed`).
//!
//! The 512 signed monomials of the ring are named by 9 bits: s = y mod 256
//! and the sign from bit 8. For n ≤ 512 members the code is over GF(2^9),
//! k = 29: the 256 bits of the identity are the coefficients m_0 … m_28
//! of P(X) (least significant bit of byte 0 first), and member i reads
//! y_i = P(α_i) with α_i the element whose bits are i. Two different
//! identities give the same challenge to at most k − 1 = 28 members, whatever
//! they are: P − P′ is nonzero of degree at most 28 and has at most 28 roots.
//!
//! Above 512 members the field is GF(2^m), m = 10 or 11, for distinct
//! points, and the challenge is the low 9 bits φ(y) of the symbol. φ is
//! GF(2)-linear with a kernel of 2^(m − 9) elements, so two identities give
//! the same challenge at member i exactly when D = P − P′ takes a value of the
//! kernel there. The constant coefficient carries only 9 bits of the identity,
//! so D is never a nonzero constant of the kernel; for each kernel value c,
//! D − c is then nonzero of degree at most k − 1, and the agreement is at
//! most 2^(m − 9)·(k − 1): 50 at m = 10 (k = 26), 92 at m = 11 (k = 24).

/// Bits of a challenge's name.
const NAME: u8 = 9;

/// GF(2^m) for m = 9, 10, 11: an element is a `u16` whose bit i is the
/// coefficient of X^i, modulo X^9 + X^4 + 1, X^10 + X^3 + 1 or X^11 + X^2 + 1
/// (Lean `SlotEncryption.low`). Messages are short and evaluations few:
/// shift-and-add, no tables.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) struct Gf2m {
    bits: u8,
}

impl Gf2m {
    pub(crate) fn new(bits: u8) -> Option<Self> {
        (NAME..=11).contains(&bits).then_some(Self { bits })
    }

    /// The modulus with its X^m bit.
    fn modulus(&self) -> u16 {
        [0x211, 0x409, 0x805][usize::from(self.bits - NAME)]
    }

    pub(crate) fn mul(&self, mut a: u16, mut b: u16) -> u16 {
        let top = 1u16 << self.bits;
        let mut r = 0;
        while b != 0 {
            if b & 1 == 1 {
                r ^= a;
            }
            b >>= 1;
            a <<= 1;
            if a & top != 0 {
                a ^= self.modulus();
            }
        }
        r
    }

    /// The value at `x` of the polynomial with coefficients `poly`, lowest
    /// degree first (Horner).
    pub(crate) fn evaluate(&self, poly: &[u16], x: u16) -> u16 {
        poly.iter().rev().fold(0, |acc, &c| self.mul(acc, x) ^ c)
    }

    /// a^(2^m − 2).
    #[cfg(test)]
    fn inv(&self, a: u16) -> u16 {
        let mut e = (1u32 << self.bits) - 2;
        let (mut base, mut acc) = (a, 1u16);
        while e != 0 {
            if e & 1 == 1 {
                acc = self.mul(acc, base);
            }
            base = self.mul(base, base);
            e >>= 1;
        }
        acc
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChallengeCode {
    field: Gf2m,
    k: usize,
}

impl ChallengeCode {
    /// The code for a committee of n ≤ 2048 members.
    pub fn for_committee(n: usize) -> Option<Self> {
        let m = (NAME..=11).find(|&m| n <= 1 << m)?;
        let field = Gf2m::new(m)?;
        // 9 bits in m_0, m bits in each of the others, 256 in all.
        let k = 1 + (256 - usize::from(NAME)).div_ceil(usize::from(m));
        Some(Self { field, k })
    }

    pub fn bits(&self) -> u8 {
        self.field.bits
    }

    pub fn k(&self) -> usize {
        self.k
    }

    /// The most members at which two different identities give the same
    /// challenge.
    pub fn max_agreement(&self) -> usize {
        (1 << (self.field.bits - NAME)) * (self.k - 1)
    }

    /// The coefficients of P: 9 bits of the identity in m_0, then m bits per
    /// coefficient.
    pub fn message(&self, id: &[u8; 32]) -> Vec<u16> {
        let m = usize::from(self.field.bits);
        let bit = |at: usize| at < 256 && (id[at / 8] >> (at % 8)) & 1 == 1;
        let mut out = Vec::with_capacity(self.k);
        let mut at = 0;
        for s in 0..self.k {
            let width = if s == 0 { usize::from(NAME) } else { m };
            out.push(
                (0..width)
                    .filter(|&b| bit(at + b))
                    .fold(0u16, |acc, b| acc | 1 << b),
            );
            at += width;
        }
        out
    }

    /// Member `i`'s challenge for the identity `id`: (shift, sign).
    pub fn challenge(&self, id: &[u8; 32], i: usize) -> (usize, i32) {
        let y = self.field.evaluate(&self.message(id), i as u16);
        monomial(y & ((1 << NAME) - 1))
    }
}

/// The signed monomial a 9-bit name stands for: X^(name mod 256), with
/// sign + when bit 8 is set. One to one: equal challenges are equal names.
fn monomial(name: u16) -> (usize, i32) {
    (
        usize::from(name & 0xff),
        if name >> 8 == 1 { 1 } else { -1 },
    )
}

impl ChallengeCode {
    /// The identity of a message, if it is one: the inverse of
    /// [`ChallengeCode::message`].
    pub fn identity(&self, msg: &[u16]) -> Option<[u8; 32]> {
        let m = usize::from(self.field.bits);
        let mut id = [0u8; 32];
        let mut at = 0;
        for (s, &sym) in msg.iter().enumerate() {
            let width = if s == 0 { usize::from(NAME) } else { m };
            for b in 0..width {
                if (sym >> b) & 1 == 1 {
                    if at + b >= 256 {
                        return None;
                    }
                    id[(at + b) / 8] |= 1 << ((at + b) % 8);
                }
            }
            if sym >> width != 0 {
                return None;
            }
            at += width;
        }
        Some(id)
    }

    /// The identity whose challenges equal those of `id` at exactly the
    /// members `at`, which meets [`ChallengeCode::max_agreement`]: its
    /// message differs from id's by the polynomial with those roots and
    /// leading coefficient 1. For the simulator and tests. `None` unless the
    /// code is over GF(2^9) and `at` is k − 1 distinct members.
    pub fn twin(&self, id: &[u8; 32], at: &[u16]) -> Option<[u8; 32]> {
        let distinct = at.iter().collect::<std::collections::BTreeSet<_>>().len() == at.len();
        if self.field.bits != NAME || at.len() != self.k - 1 || !distinct || at.iter().any(|&r| r >> NAME != 0) {
            return None;
        }
        let mut d = vec![1u16];
        for &r in at {
            let mut next = vec![0u16; d.len() + 1];
            for (deg, &c) in d.iter().enumerate() {
                next[deg + 1] ^= c;
                next[deg] ^= self.field.mul(c, r);
            }
            d = next;
        }
        let msg: Vec<u16> = self.message(id).iter().zip(&d).map(|(a, b)| a ^ b).collect();
        self.identity(&msg)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn names_are_one_to_one() {
        let all: std::collections::BTreeSet<_> = (0..1u16 << NAME).map(monomial).collect();
        assert_eq!(all.len(), 1 << NAME);
    }

    /// Each modulus gives a field: every nonzero element has the inverse `inv` finds, and X generates the
    /// multiplicative group. The product is Lean's `Words.gmul`, which adds the multiplicand from the top bit of
    /// the multiplier down.
    #[test]
    fn every_degree_is_a_field() {
        for bits in NAME..=11 {
            let f = Gf2m::new(bits).unwrap();
            let q = 1u16 << bits;
            let low = f.modulus() ^ q;
            let lean = |a: u16, b: u16| {
                (0..bits).rev().fold(0u16, |acc, n| {
                    let shifted = ((acc << 1) & (q - 1)) ^ if acc >> (bits - 1) & 1 == 1 { low } else { 0 };
                    shifted ^ if a >> n & 1 == 1 { b } else { 0 }
                })
            };
            for a in 1..q {
                assert_eq!(f.mul(a, f.inv(a)), 1, "GF(2^{bits}): {a}");
                for b in (0..q).step_by(if bits == NAME { 1 } else { 7 }) {
                    assert_eq!(f.mul(a, b), lean(a, b), "GF(2^{bits}): {a} * {b}");
                }
            }
            let mut x = 1u16;
            for i in 1..q {
                x = f.mul(x, 2);
                assert_eq!(x == 1, i == q - 1, "GF(2^{bits}): X^{i}");
            }
        }
        assert!(Gf2m::new(8).is_none() && Gf2m::new(12).is_none());
    }

    /// Lean `SlotEncryption.challenge_kat` and `tooth_agreement_meets_28`, whose second identity is the twin here:
    /// a name is `shift + 256` for the sign +.
    #[test]
    fn challenges_are_the_lean_ones() {
        let name = |n: usize, i: usize| {
            let (shift, sign) = ChallengeCode::for_committee(n).unwrap().challenge(&[0x5a; 32], i);
            shift + if sign == 1 { 256 } else { 0 }
        };
        assert_eq!((name(512, 77), name(1024, 777), name(2048, 1777)), (368, 342, 67));
        // Bytes 0, 1, …, 31: an identity that another order of bytes or of bits in a byte reads differently.
        let rising = |n: usize, i: usize| {
            let id: [u8; 32] = std::array::from_fn(|at| at as u8);
            let (shift, sign) = ChallengeCode::for_committee(n).unwrap().challenge(&id, i);
            shift + if sign == 1 { 256 } else { 0 }
        };
        assert_eq!((rising(512, 77), rising(1024, 777), rising(2048, 1777)), (503, 98, 371));
        let code = ChallengeCode::for_committee(512).unwrap();
        let roots: Vec<u16> = (0..28).map(|j| 5 * j + 3).collect();
        let mut twin = code.twin(&[0x5a; 32], &roots).unwrap();
        twin.reverse();
        let hex: String = twin.iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(hex, "4fbe63b980261a5052dc78e8dc761149855abd6273e019a67ac45b0a267f67cc");
    }

    #[test]
    fn parameters() {
        let c = |n| ChallengeCode::for_committee(n).unwrap();
        assert_eq!(
            (c(16).bits(), c(16).k(), c(16).max_agreement()),
            (9, 29, 28)
        );
        assert_eq!(
            (c(512).bits(), c(512).k(), c(512).max_agreement()),
            (9, 29, 28)
        );
        assert_eq!(
            (c(513).bits(), c(513).k(), c(513).max_agreement()),
            (10, 26, 50)
        );
        assert_eq!(
            (c(2048).bits(), c(2048).k(), c(2048).max_agreement()),
            (11, 24, 92)
        );
        assert!(ChallengeCode::for_committee(2049).is_none());
        // Two identities that differ in the bits just past the first 9 differ
        // in m_1, not in a kernel value of m_0: their challenges agree at
        // no more than the bound (a constant difference in the kernel
        // would make them agree everywhere).
        for n in [1024, 2048] {
            let code = c(n);
            for at in [9usize, 10] {
                let mut other = [0x77u8; 32];
                other[at / 8] ^= 1 << (at % 8);
                let agree = (0..n)
                    .filter(|&i| code.challenge(&[0x77; 32], i) == code.challenge(&other, i))
                    .count();
                assert!(agree <= code.max_agreement(), "n = {n}, bit {at}: {agree}");
            }
        }
        // Every bit of the identity is in the message, once.
        for n in [128, 1024, 2048] {
            let code = c(n);
            for at in 0..256 {
                let mut id = [0u8; 32];
                id[at / 8] = 1 << (at % 8);
                let msg = code.message(&id);
                assert_eq!(
                    msg.iter().map(|s| s.count_ones()).sum::<u32>(),
                    1,
                    "n = {n}, bit {at}"
                );
            }
        }
    }

    /// At m = 9 the bound is met exactly, by two identities whose
    /// messages differ by Π (X − α_j) over 28 chosen members. At m = 11 the
    /// folding adds agreement: a difference that is 0 at member 0 and a
    /// nonzero kernel value at 23 others gives 24 > k − 1 equal
    /// challenges, and no difference gives more than 92.
    #[test]
    fn the_bound_is_met() {
        let code = ChallengeCode::for_committee(512).unwrap();
        let roots: Vec<u16> = (0..28u16).map(|j| 5 * j + 3).collect();
        let id = [0x5au8; 32];
        let twin = code.twin(&id, &roots).unwrap();
        assert_eq!(code.identity(&code.message(&twin)), Some(twin));
        let same: Vec<usize> = (0..512)
            .filter(|&i| code.challenge(&id, i) == code.challenge(&twin, i))
            .collect();
        assert_eq!(
            same,
            roots.iter().map(|&r| usize::from(r)).collect::<Vec<_>>()
        );

        let code = ChallengeCode::for_committee(2048).unwrap();
        let f = Gf2m::new(11).unwrap();
        let mut xs: Vec<u16> = (1..=23).map(|j| 7 * j).collect();
        let mut ys = vec![1u16 << 9; 23];
        xs.push(0);
        ys.push(0);
        let d = interpolate(&f, &xs, &ys);
        assert_eq!(d.len(), code.k());
        let base = code.message(&id);
        let other: Vec<u16> = base.iter().zip(&d).map(|(a, b)| a ^ b).collect();
        let fold = |m: &[u16], i: usize| f.evaluate(m, i as u16) & 511;
        let agree = (0..2048)
            .filter(|&i| fold(&base, i) == fold(&other, i))
            .count();
        assert!(agree >= 24 && agree <= code.max_agreement(), "{agree}");
    }

    fn interpolate(f: &Gf2m, xs: &[u16], ys: &[u16]) -> Vec<u16> {
        let mut out = vec![0u16; xs.len()];
        for (j, (&xj, &yj)) in xs.iter().zip(ys).enumerate() {
            // basis polynomial L_j
            let mut basis = vec![1u16];
            let mut denom = 1u16;
            for (m, &xm) in xs.iter().enumerate() {
                if m == j {
                    continue;
                }
                let mut next = vec![0u16; basis.len() + 1];
                for (d, &c) in basis.iter().enumerate() {
                    next[d + 1] ^= c;
                    next[d] ^= f.mul(c, xm);
                }
                basis = next;
                denom = f.mul(denom, xj ^ xm);
            }
            let scale = f.mul(yj, f.inv(denom));
            for (o, &b) in out.iter_mut().zip(&basis) {
                *o ^= f.mul(b, scale);
            }
        }
        out
    }
}
